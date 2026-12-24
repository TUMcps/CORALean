import CORALean.NN.Operations.CrownNetWindowBounds
import CORALean.NN.Layers.Operations.Conv2dGeometryMat
import CORALean.NN.Layers.Operations.Conv2dGeometryReads
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The op `neuralNetwork.windowBounds`: CROWN's bounds on the neurons' windows

CORA.cpp's `priv_window_bounds` on a chain of convolutions with a ReLU between them. A layer is a
convolution (the fields of `neuralNetwork.evaluate`'s `conv`), all but the last with the bounds `l`,
`u` of its outputs. Every entry of `windows`, a `pixel` of the last layer's output with some of its
`channels`, is bounded on the net of its receptive field over the box `|z - x| ≤ r`. The windows
are padded to the widest one with empty slots. The bounds hold of the neurons where the ReLUs'
inputs lie in their bounds (`CrownNet.windowBounds_holds`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* per window the pixels of every layer, the input's first, and the bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The `len` counts of field `name`, `dflt` if the field is missing. -/
private def aux_nats (j : Json) (name : String) (dflt : List ℕ) : Except String (List ℕ) := do
  if (fieldOpt j name).isNone && !dflt.isEmpty then return dflt
  (← arrField j name).toList.mapM fun v => match v.getNat? with
    | .ok k => pure k
    | .error _ => throw s!"windowBounds: `{name}` holds nonnegative integers"

/-- The geometry of the convolution `layer` with `co` outputs per pixel. -/
private def aux_geometry (layer : Json) (co : ℕ) : Except String Conv2dGeometry := do
  let dims ← aux_nats layer "input" []
  let ks ← aux_nats layer "kshape" []
  let st ← aux_nats layer "stride" [1, 1]
  let dl ← aux_nats layer "dilation" [1, 1]
  let pd ← aux_nats layer "pads" [0, 0, 0, 0]
  let [C, H, Wd] := dims | throw "windowBounds: `input` is a channel count, a height and a width"
  let ([kh, kw], [sh, sw], [dh, dw], [pt, pl, pb, pr]) := (ks, st, dl, pd)
    | throw "windowBounds: a convolution's `kshape`, `stride`, `dilation` or `pads` is too short"
  let groups := ((fieldOpt layer "groups").bind (·.getNat?.toOption)).getD 1
  -- the same conditions as `evaluate`'s
  if groups = 0 ∨ C % groups ≠ 0 ∨ co % groups ≠ 0 ∨ co = 0 then
    throw s!"windowBounds: `groups` {groups} must divide the {C} inputs and {co} outputs"
  if sh = 0 ∨ sw = 0 ∨ dh = 0 ∨ dw = 0 ∨ kh = 0 ∨ kw = 0 then
    throw "windowBounds: the kernel, the stride and the dilation must be positive"
  if H + pt + pb < dh * (kh - 1) + 1 ∨ Wd + pl + pr < dw * (kw - 1) + 1 then
    throw "windowBounds: the kernel is larger than the padded input"
  pure { C, H, Wd, outC := co, kh, kw, sh, sw, dh, dw, pt, pl, pb, pr, groups }

/-- The chain of the convolutions from the one reading the `n` inputs on, and their geometries. -/
private def aux_build (dops : DtypeOps 𝕋) : (n : ℕ) → List Json →
    Except String (List Conv2dGeometry × Σ k, CrownNet 𝕋 n k)
  | n, [] => pure ([], ⟨n, .nil⟩)
  | n, layer :: rest => do
    checkFields "windowBounds" layer ["kind", "kernel", "kshape", "input", "stride", "dilation",
      "pads", "groups", "b", "l", "u"]
    let d ← parseMatDyn dops.readExact (← field layer "kernel")
    let g ← aux_geometry layer d.r
    if g.inDim ≠ n then throw s!"windowBounds: a layer reads {g.inDim} entries, not {n}"
    if h : d.r = g.outC ∧ d.c = g.taps then
      let b ← parseVecFixed dops.readExact g.outDim (← field layer "b")
      -- the stencil, stored
      let W : Vector (Vector 𝕋 n) g.outDim := Vector.ofFn fun i => Vector.ofFn fun j =>
        g.mat (fun o l => d.M (Fin.cast h.1.symm o) (Fin.cast h.2.symm l)) i j
      if rest.isEmpty then
        return ([g], ⟨g.outDim, .linear (fun i j => (W.get i).get j) b .nil⟩)
      let l ← parseVecFixed dops.readExact g.outDim (← field layer "l")
      let u ← parseVecFixed dops.readExact g.outDim (← field layer "u")
      let (gs, ⟨k, tail⟩) ← aux_build dops g.outDim rest
      -- the lines are CROWN's at the bounds, taken by the pass
      let z : Vec 𝕋 g.outDim := fun _ => FloatOps.zero
      pure (g :: gs, ⟨k, .linear (fun i j => (W.get i).get j) b
        (.act (fun _ => false) l u z z z z tail)⟩)
    else throw s!"windowBounds: `kernel` has {d.c} columns, not {g.taps}"

/-- The pixels that every layer of `gs` reads for the output pixel `p`, the first layer's first. -/
private def aux_pixels (gs : List Conv2dGeometry) (p : ℕ) : List (List ℕ) :=
  gs.foldr (fun g acc => g.reads ((acc.headD []).map some) :: acc) [[p]]

/-- The slots of `C` channels at `pixels` of an image of `P` pixels, padded to `m` pixels. -/
private def aux_slots (C P : ℕ) (pixels : List (Option ℕ)) : Array (Option ℕ) :=
  ((List.range C).flatMap fun c => pixels.map (·.map (c * P + ·))).toArray


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The bounds of the channels of every window. -/
def windowBoundsOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "windowBounds"
  checkFields op req ["layers", "x", "r", "windows", "steps", "step", "beta1_pow", "beta2_pow",
    "adam_floor"]
  let ⟨n, x⟩ ← parseVecDyn dops.readExact (← field req "x")
  let r ← parseVecFixed dops.readExact n (← field req "r")
  let (gs, ⟨_, F⟩) ← aux_build dops n (← arrField req "layers").toList
  let some gk := gs.getLast? | throw s!"{op}: no layers"
  -- Adam's numbers, none without steps
  let list (name : String) : Except String (List 𝕋) := match fieldOpt req name with
    | none => pure []
    | some j => return List.ofFn (← parseVecDyn dops.readExact j).2
  let scalar (name : String) : Except String 𝕋 :=
    if (fieldOpt req name).isNone then pure FloatOps.zero
    else return ← dops.readExact name (← scalarField req name)
  let steps := ((fieldOpt req "steps").bind (·.getNat?.toOption)).getD 0
  let o : SetBasedNet.AdamOptions 𝕋 := {
    beta1Pow := ← list "beta1_pow", beta2Pow := ← list "beta2_pow"
    adamFloor := ← scalar "adam_floor" }
  if o.beta1Pow.length < steps ∨ o.beta2Pow.length < steps then
    throw s!"{op}: `beta1_pow` and `beta2_pow` need a power per step, {steps}"
  -- the windows' pixels, padded to the widest of the layer
  let entries ← (← arrField req "windows").toList.mapM fun j => do
    checkFields op j ["pixel", "channels"]
    pure (← natField j "pixel", ← natArrField j "channels")
  if entries.any fun e => gk.Ho * gk.Wo ≤ e.1 ∨ e.2.any (gk.outC ≤ ·) then
    throw s!"{op}: a window names no neuron of the last layer"
  let pixels := entries.map fun e => aux_pixels gs e.1
  let widths := (List.range (gs.length + 1)).map fun j =>
    (pixels.map fun p => (p.getD j []).length).foldl max 1
  let padded := pixels.map fun p => (p.zip widths).map fun (v, m) =>
    v.map some ++ List.replicate (m - v.length) none
  -- each window's bounds
  let step ← scalar "step"
  let bounds ← (entries.zip padded).mapM fun (e, p) => do
    let I := aux_slots (gs.headD gk).C ((gs.headD gk).H * (gs.headD gk).Wd) (p.headD [])
    let O := ((gs.zip p.tail).dropLast.map fun (g, v) => aux_slots g.outC (g.Ho * g.Wo) v) ++
      [e.2.map fun c => some (c * (gk.Ho * gk.Wo) + e.1)]
    match F.windowBounds x r o steps step I O with
    | some L => pure L
    | none => throw s!"{op}: a window misses an input that it reads"
  let show' (f : Option ℕ × 𝕋 × 𝕋 → 𝕋) : Json := Json.arr (bounds.map fun L =>
    let v := (L.map f).toArray
    printVec dops.showExact (n := v.size) fun i => v[i]).toArray
  pure [("pixels", Json.arr (padded.map fun p => Json.arr (p.map fun v =>
      Json.arr (v.map fun i => i.elim Json.null Lean.toJson).toArray).toArray).toArray),
    ("lower", show' (·.2.1)), ("upper", show' (·.2.2))]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

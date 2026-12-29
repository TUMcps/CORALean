import CORALean.NN.Layers.Operations.ActivationNameDerivRange
import CORALean.NN.Layers.Operations.ActivationNameImage
import CORALean.NN.Layers.Operations.ProductLineBackward
import CORALean.NN.Layers.Operations.ProductSetPlaneBackward
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The ops `nnLayer.derivative`, `activationImage` and `productBackward`

`derivative` is the range of the derivative of an activation over boxes, neuron by neuron
(`ActivationName.derivRange_mem`, `ActivationName.fn_hasDerivAt`), or a product's
partial derivatives (`productDerivative_hasDerivAt`). `activationImage` is the image of a box under
an activation (`ActivationName.image_mem`). `productBackward` takes rows on a product
layer's outputs to rows on its operands (`productLineBackward_le`), with `mix` and `side`
at planes of each row's own (`productSetPlaneBackward_le`).

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the response fields, or an error message
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The activation of a name, none for `product`. -/
private def aux_name (op : String) (req : Json) : Except String (Option ActivationName) :=
  match (fieldOpt req "activation").bind (·.getStr?.toOption) with
  | some "identity" => pure (some .identity)
  | some "relu" => pure (some .relu)
  | some "sigmoid" => pure (some .sigmoid)
  | some "tanh" => pure (some .tanh)
  | some "exp" => pure (some .exp)
  | some "sin" => pure (some .sin)
  | some "cos" => pure (some .cos)
  | some "reciprocal" => pure (some .reciprocal)
  | some "square" => pure (some .square)
  | some "cube" => pure (some .cube)
  | some "sign" => pure (some .sign)
  | some "floor" => pure (some .floor)
  | some "product" => pure none
  | _ => throw s!"{op}: `activation` is not served"


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The derivatives of `activation` over the boxes `[l, u]`. -/
def layerDerivativeOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "derivative"
  checkFields op req ["activation", "l", "u", "k"]
  let ⟨m, l⟩ ← parseVecDyn dops.readExact (← field req "l")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  if !(List.finRange m).all fun i => FloatOps.le (l i) (u i) then
    throw s!"{op}: `l` must not be above `u`"
  -- the reduction depth of the elementary functions
  let k ← if (fieldOpt req "k").isSome then natField req "k" else pure 12
  match ← aux_name op req with
  | some f =>
    let D ← (List.finRange m).mapM fun i => match f.derivRange k (l i) (u i) with
      | some I => pure I
      | none => throw s!"{op}: an exponential's argument is above `2 ^ k / 2`"
    pure [("slope", printIntervalVec dops.showExact
      ⟨fun i : Fin m => (D.getD i ⟨FloatOps.zero, FloatOps.zero⟩).inf,
        fun i => (D.getD i ⟨FloatOps.zero, FloatOps.zero⟩).sup⟩)]
  -- a product: the other operand
  | none =>
    if h : m / 2 + m / 2 = m then
      let D := Interval.materialise (𝕋 := 𝕋) ⟨productDerivative fun i => l (Fin.cast h i),
        productDerivative fun i => u (Fin.cast h i)⟩
      pure [("slope", printIntervalVec dops.showExact D)]
    else throw s!"{op}: a product needs an even width, not {m}"

/-- The images of the boxes `[l, u]` under `activation` (`ActivationName.image_mem`). -/
def layerImageOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "activationImage"
  checkFields op req ["activation", "l", "u", "k"]
  let ⟨m, l⟩ ← parseVecDyn dops.readExact (← field req "l")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  if !(List.finRange m).all fun i => FloatOps.le (l i) (u i) then
    throw s!"{op}: `l` must not be above `u`"
  let k ← if (fieldOpt req "k").isSome then natField req "k" else pure 12
  let some f ← aux_name op req | throw s!"{op}: a product has no image"
  let D ← (List.finRange m).mapM fun i => match f.image k 24 (l i) (u i) with
    | some I => pure I
    | none => throw s!"{op}: an exponential's argument is above `2 ^ k / 2`"
  pure [("image", printIntervalVec dops.showExact
    ⟨fun i : Fin m => (D.getD i ⟨FloatOps.zero, FloatOps.zero⟩).inf,
      fun i => (D.getD i ⟨FloatOps.zero, FloatOps.zero⟩).sup⟩)]

/-- The rows `Lambda` on a product's outputs, their constants `c`, before the layer, at a
positive least scale `τ` and the margins `w₁`, `w₂` of the line. -/
def productBackwardOp (dops : DtypeOps 𝕋) (req : Json) (τ : 𝕋) (w₁ : ℕ → Except String 𝕋)
    (w₂ : 𝕋) : Resp := do
  let op := "productBackward"
  checkFields op req ["Z", "dr", "p", "tiny", "l", "u", "Lambda", "c", "mix", "side"]
  let dz ← parseZonotope dops.readExact (← field req "Z")
  let p ← natField req "p"
  let m := dz.n
  let dr : Vec 𝕋 m ← match fieldOpt req "dr" with
    | none => pure fun _ => FloatOps.zero
    | some j => parseVecFixed dops.readExact m j
  let l ← parseVecFixed dops.readExact m (← field req "l")
  let u ← parseVecFixed dops.readExact m (← field req "u")
  let ⟨R, Λ⟩ ← parseMatColsFixed dops.readExact m (← field req "Lambda")
  let c ← parseVecFixed dops.readExact R (← field req "c")
  -- the rows through the line of the operands' set
  let w₁ ← w₁ dz.Z.h
  if h : m / 2 + m / 2 = m then
    let at' (v : Vec 𝕋 m) : Vec 𝕋 (m / 2 + m / 2) := fun i => v (Fin.cast h i)
    let G : Mat 𝕋 (m / 2 + m / 2) dz.Z.h := fun k j => dz.Z.G j (Fin.cast h k)
    -- the line of the set, or mixed per row with McCormick's planes
    let S ← if (fieldOpt req "mix").isSome then do
        let rows (name : String) := do
          let d ← parseMatDyn dops.readExact (← field req name)
          if hd : d.r = R ∧ d.c = m / 2 then
            pure fun (i : Fin R) (j : Fin (m / 2)) =>
              d.M (Fin.cast hd.1.symm i) (Fin.cast hd.2.symm j)
          else throw s!"{op}: `{name}` needs a row of {m / 2} products per row of `Lambda`"
        let mix ← rows "mix"
        let side ← rows "side"
        pure (Vector.ofFn fun i : Fin R => productSetPlaneBackward p τ w₁ w₂ w₂ (mix i) (side i)
          (at' dz.Z.c) G (at' dr) (at' l) (at' u) (at' (Λ i)) (c i))
      else pure (Vector.ofFn fun i : Fin R => productLineBackward p τ w₁ w₂ (at' dz.Z.c) G
        (at' dr) (at' l) (at' u) (at' (Λ i)) (c i))
    pure [("Lambda", printMat dops.showExact fun i j => (S.get i).1 j),
      ("c", printVec dops.showExact fun i => (S.get i).2)]
  else throw s!"{op}: `Z` needs an even dimension, not {m}"

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

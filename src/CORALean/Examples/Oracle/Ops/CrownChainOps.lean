import CORALean.NN.Operations.CrownChainLayerBounds
import CORALean.NN.Operations.CrownChainTighten
import CORALean.NN.Layers.Operations.CubeRelaxation
import CORALean.NN.Layers.Operations.ExpChordRelaxation
import CORALean.NN.Layers.Operations.ProductLine
import CORALean.NN.Layers.Operations.ReciprocalRelaxation
import CORALean.Examples.Oracle.Ops.AscentCodec
import CORALean.Examples.Oracle.Ops.LineMargins
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# CROWN's bounds of chains with products, softmaxes and smooth layers

`neuralNetwork.backwardBound` and `neuralNetwork.crownBounds` where a layer is neither `linear` nor
`relu`: `exp`, `reciprocal`, `cube`, `product` or `softmax`, each with the bounds of its inputs, the
first `carry` of them carried on. The bounds of the rows hold at any slopes
(`CrownChain.backwardBound_le`), those of the layers where the given ones do
(`CrownChain.tighten_traces`).

## Inputs
* `req` – request

## Output
* the reply of `CrownOps.lean`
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

/-- The bounds `l`, `u` of `n` entries and the first `carry` of them. -/
private def aux_bounds (dops : DtypeOps 𝕋) (n : ℕ) (layer : Json) (l u carry : String) :
    Except String (Vec 𝕋 n × Vec 𝕋 n × ℕ) := do
  let lo ← parseVecFixed dops.readExact n (← field layer l)
  let hi ← parseVecFixed dops.readExact n (← field layer u)
  let c ← if (fieldOpt layer carry).isNone then pure 0 else natField layer carry
  if n < c then throw s!"`{carry}` is {c} of {n} entries"
  pure (lo, hi, c)

/-- The exponential's line at CORA.cpp's margin, its arguments within the range of `expUp`. -/
private def aux_exp (dops : DtypeOps 𝕋) {n : ℕ} (layer : Json) (u : Vec 𝕋 n) (c : ℕ) :
    Except String (Relaxation 𝕋) := do
  let k ← natField layer "k"
  let range := (List.finRange n).all fun i => i.val < c || FloatOps.le (u i) (expArgBound k)
  if !range then throw "exp: every neuron's `u` must be at most 2^k / 2"
  pure (expChordRelaxation k (← natField layer "p") (← tinyOf dops layer) bandMargin)

/-- A product layer: the operands' line on their set `Z` with the radii `dr`, at CORA.cpp's
margins. -/
private def aux_product (dops : DtypeOps 𝕋) (op : String) {n k : ℕ} (layer : Json)
    (rest : CrownChain 𝕋 n k) : Except String (CrownChain 𝕋 n k) := do
  let (l, u, c) ← aux_bounds dops n layer "l" "u" "carry"
  let dz ← parseZonotope dops.readExact (← field layer "Z")
  let dr : Vec 𝕋 dz.n ← match fieldOpt layer "dr" with
    | none => pure fun _ => FloatOps.zero
    | some j => parseVecFixed dops.readExact dz.n j
  let q := dz.n / 2
  if h : c + (q + q) = n ∧ q + q = dz.n then
    -- 1. the line of each product, its set's two rows
    let p ← natField layer "p"
    let τ ← tinyOf dops layer
    let w ← epsTimes dops (2 * (dz.Z.h + 2) + 16)
    let at₁ (i : Fin q) : Fin dz.n := Fin.cast h.2 (Fin.castAdd q i)
    let at₂ (i : Fin q) : Fin dz.n := Fin.cast h.2 (Fin.natAdd q i)
    let line : Vector (𝕋 × 𝕋) q := Vector.ofFn fun i =>
      productLine p τ w bandMargin (dz.Z.c (at₁ i)) (dz.Z.c (at₂ i))
        (fun j => dz.Z.G j (at₁ i)) (fun j => dz.Z.G j (at₂ i)) (dr (at₁ i)) (dr (at₂ i))
    -- 2. its slopes, the other operand's center, and its offsets
    let m : Vec 𝕋 (q + q) := Fin.addCases (fun i => dz.Z.c (at₂ i)) fun i => dz.Z.c (at₁ i)
    let bl : Vec 𝕋 (q + q) := Fin.addCases
      (fun i => subDown (line.get i).1 (line.get i).2) fun _ => FloatOps.zero
    let bu : Vec 𝕋 (q + q) := Fin.addCases
      (fun i => FloatOps.addUp (line.get i).1 (line.get i).2) fun _ => FloatOps.zero
    pure (h.1 ▸ CrownChain.product (h.1.symm ▸ l) (h.1.symm ▸ u) m bl bu bandMargin
      (h.1.symm ▸ rest))
  else throw s!"{op}: `Z` has {dz.n} rows, not two per product of the {n} entries after {c} carried"

/-- The layers from the one reading `n` entries on. -/
private def aux_chain (dops : DtypeOps 𝕋) (op : String) :
    (n : ℕ) → List Json → Except String (Σ k, CrownChain 𝕋 n k)
  | n, [] => pure ⟨n, .nil⟩
  | n, layer :: rest => do
    let kind ← strField layer "kind"
    -- an activation by its relaxation
    let act (fields : List String) (R : Vec 𝕋 n → ℕ → Except String (Option (Relaxation 𝕋))) := do
      checkFields op layer (["kind", "l", "u", "carry"] ++ fields)
      let (l, u, c) ← aux_bounds dops n layer "l" "u" "carry"
      let R ← R u c
      let ⟨k, tail⟩ ← aux_chain dops op n rest
      pure ⟨k, .act (fun i => i.val < c) R l u tail⟩
    match kind with
    | "linear" =>
      checkFields op layer ["kind", "W", "b"]
      let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
      let b ← parseVecFixed dops.readExact m (← field layer "b")
      let ⟨k, tail⟩ ← aux_chain dops op m rest
      pure ⟨k, .linear W b tail⟩
    | "relu" => act [] fun _ _ => pure none
    | "exp" => act ["k", "p", "tiny"] fun u c => some <$> aux_exp dops layer u c
    | "reciprocal" => act ["p"] fun _ _ => do
      pure (some (reciprocalRelaxation (← natField layer "p") bandMargin))
    | "cube" => act ["p"] fun _ _ => do
      pure (some (cubeRelaxation (← natField layer "p") (halvings 46)))
    -- the layers that read more than one entry
    | "product" =>
      checkFields op layer ["kind", "l", "u", "carry", "Z", "dr", "p", "tiny"]
      let ⟨k, tail⟩ ← aux_chain dops op n rest
      pure ⟨k, ← aux_product dops op layer tail⟩
    | "softmax" =>
      checkFields op layer ["kind", "l", "u", "carry", "k", "p", "tiny", "W", "b", "sum_l", "sum_u",
        "sum_carry"]
      -- 1. the exponentials, and 2. their sums with the reciprocals
      let (l, u, c) ← aux_bounds dops n layer "l" "u" "carry"
      let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
      let b ← parseVecFixed dops.readExact m (← field layer "b")
      let (l', u', c') ← aux_bounds dops m layer "sum_l" "sum_u" "sum_carry"
      let d ← natField layer "p"
      let ⟨k, tail⟩ ← aux_chain dops op m rest
      pure ⟨k, .softmax { p := fun i => i.val < c, R := ← aux_exp dops layer u c, l, u, W, b
                          p' := fun i => i.val < c', R' := reciprocalRelaxation d bandMargin, l', u'
                          k := ← natField layer "k", d, w₁ := bandMargin
                          w₂ := ← epsTimes dops (4 * (n - c + 4)) } tail⟩
    | k => throw s!"{op}: a layer's `kind` must be linear, relu, exp, reciprocal, cube, product or \
        softmax, not `{k}`"

/-- The box, the chain and the share of McCormick's planes, if any. -/
private def aux_request (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (Σ n k, Vec 𝕋 n × Vec 𝕋 n × CrownChain 𝕋 n k × Option 𝕋) := do
  let ⟨n, x₀⟩ ← parseVecDyn dops.readExact (← field req "x")
  let r ← parseVecFixed dops.readExact n (← field req "r")
  let ⟨k, net⟩ ← aux_chain dops op n (← arrField req "layers").toList
  let products ← match fieldOpt req "product_start" with
    | none => pure none
    | some _ => some <$> dops.readExact "product_start" (← scalarField req "product_start")
  pure ⟨n, k, x₀, r, net, products⟩

/-- A list of numbers as a column. -/
private def aux_column (dops : DtypeOps 𝕋) (v : Array 𝕋) : Json :=
  printVec dops.showExact (n := v.size) fun i => v[i]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether a request needs the ops of this file. -/
def isCrownChain (req : Json) : Except String Bool := do
  let kinds ← (← arrField req "layers").toList.mapM (strField · "kind")
  pure ((fieldOpt req "product_start").isSome || kinds.any fun k => k ≠ "linear" && k ≠ "relu")

/-- CROWN's lower bound of every row of `C`, with `steps` the best along an ascent on the slopes,
and per row what each step takes and gives. -/
def chainBackwardBoundOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "backwardBound"
  checkFields op req (["layers", "x", "r", "C", "product_start"] ++ ascentFields)
  let ⟨_, k, x₀, r, net, products⟩ ← aux_request dops op req
  let ⟨p, C⟩ ← parseMatColsFixed dops.readExact k (← field req "C")
  let (steps, step, o) ← ascentOf dops op req
  let lower := ("lower", printVec dops.showExact fun (q : Fin p) =>
    net.bestBound products (C q) x₀ r o steps step)
  if steps = 0 then return [lower]
  let start := net.startSlopes products
  pure [lower, ("steps", Json.arr ((List.finRange p).map fun q =>
    let slopes := SetBasedNet.slopeAscent (fun α => net.gradient α (C q) x₀ r) start o steps step
    -- a step's gradient is the one at the slopes before it
    Json.arr ((slopes.zip (start :: slopes)).map fun (α, before) => Json.mkObj
      [("gradient", Json.arr ((net.gradient before (C q) x₀ r).map (aux_column dops)).toArray),
        ("slopes", Json.arr (α.map (aux_column dops)).toArray),
        ("lower", Json.str (dops.showExact (net.backwardBound α (C q) x₀ r)))]).toArray).toArray)]

/-- The bounds of every layer's inputs, the given ones cut by CROWN's. -/
def chainBoundsOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "crownBounds"
  checkFields op req (["layers", "x", "r", "product_start"] ++ ascentFields)
  let ⟨_, _, x₀, r, net, products⟩ ← aux_request dops op req
  let (steps, step, o) ← ascentOf dops op req
  pure [("layers", Json.arr ((net.tighten products x₀ r o steps step).layerBounds.map
    fun (l, u) => Json.mkObj [("l", aux_column dops l), ("u", aux_column dops u)]).toArray)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

import CORALean.NN.Operations.CrownBackwardBoundFloat
import CORALean.NN.Operations.CrownNetLayerBounds
import CORALean.NN.Operations.CrownNetTighten
import CORALean.Examples.Oracle.Ops.AscentCodec
import CORALean.Examples.Oracle.Ops.CrownChainOps
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The ops `neuralNetwork.backwardBound` and `neuralNetwork.crownBounds`: CROWN's bounds

CORA.cpp's `priv_backward_lower` and, with `steps`, `priv_backward_alpha` on a chain of `linear`
and `relu` layers, each ReLU with the box `[l, u]` of its inputs: a lower bound of every row of `C`
over the box `|x - x₀| ≤ r` (`CrownNet.backwardBound_le`, `crownReluLines_holds`,
`CrownNet.alphaBound_le`). `crownBounds` is `priv_crown_bounds`: these passes cut the bounds of the
ReLUs' inputs, layer by layer (`CrownNet.tighten_layerBounds_hold`). Both hold where every input
lies in its given box.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* the rows' bounds and those of every step with its gradient and slopes, or the bounds of the
  layers' inputs
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Oracle

open CORALean CORALean.Float
open Lean (Json)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The layers from the one reading the `n` inputs on, as a chain; `slopes`: whether a ReLU may have
its lower slopes `alpha`, else the first `carry` neurons may be carried on as they are. -/
private def aux_build (dops : DtypeOps 𝕋) (op : String) (slopes : Bool) :
    (n : ℕ) → List Json → Except String (Σ k, CrownNet 𝕋 n k)
  | n, [] => pure ⟨n, .nil⟩
  | n, layer :: rest => do
    match ← strField layer "kind" with
    | "linear" =>
      checkFields op layer ["kind", "W", "b"]
      let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
      let b ← parseVecFixed dops.readExact m (← field layer "b")
      let ⟨k, tail⟩ ← aux_build dops op slopes m rest
      pure ⟨k, .linear W b tail⟩
    | "relu" =>
      checkFields op layer ["kind", "l", "u", if slopes then "alpha" else "carry"]
      let l ← parseVecFixed dops.readExact n (← field layer "l")
      let u ← parseVecFixed dops.readExact n (← field layer "u")
      let alpha : Fin n → Option 𝕋 ← match fieldOpt layer "alpha" with
        | none => pure fun _ => none
        | some aj => do
          let a ← parseVecFixed dops.readExact n aj
          pure fun i => some (a i)
      let carry ← if (fieldOpt layer "carry").isNone then pure 0 else natField layer "carry"
      let p : Fin n → Bool := fun i => i.val < carry
      -- CROWN's lines of each neuron
      let L : Fin n → 𝕋 × 𝕋 × 𝕋 × 𝕋 := fun i => crownNeuronLines (p i) (alpha i) (l i) (u i)
      let ⟨k, tail⟩ ← aux_build dops op slopes n rest
      pure ⟨k, .act p l u (fun i => (L i).1) (fun i => (L i).2.1)
        (fun i => (L i).2.2.1) (fun i => (L i).2.2.2) tail⟩
    | k => throw s!"{op}: a layer's `kind` must be linear or relu, not `{k}`"

/-- A list of numbers as a column. -/
private def aux_column (dops : DtypeOps 𝕋) (v : Array 𝕋) : Json :=
  printVec dops.showExact (n := v.size) fun i => v[i]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CROWN's lower bound of every row of `C` on the network's outputs, over the input box; with
`steps` the best along an ascent on the slopes, and per row what each step gives. -/
def crownBackwardBoundOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  if ← isCrownChain req then return ← chainBackwardBoundOp dops req
  let op := "backwardBound"
  checkFields op req (["layers", "x", "r", "C"] ++ ascentFields)
  let ⟨n, x₀⟩ ← parseVecDyn dops.readExact (← field req "x")
  let r ← parseVecFixed dops.readExact n (← field req "r")
  let ascent := (fieldOpt req "steps").isSome
  let ⟨k, net⟩ ← aux_build dops op true n (← arrField req "layers").toList
  let ⟨p, C⟩ ← parseMatColsFixed dops.readExact k (← field req "C")
  if !ascent then
    return [("lower", printVec dops.showExact fun (q : Fin p) => net.backwardBound (C q) x₀ r)]
  -- the ascent starts at CROWN's own slopes
  let given := fun layer => (fieldOpt layer "alpha").isSome
  if (← arrField req "layers").any given then
    throw s!"{op}: `steps` starts at CROWN's slopes, `alpha` must not be given"
  let (steps, step, o) ← ascentOf dops op req
  let rows := List.finRange p
  let make := fun α => net.withNode [] α []
  pure [("lower", printVec dops.showExact fun (q : Fin p) =>
      net.alphaBound (C q) x₀ r o steps step),
    ("steps", Json.arr (rows.map fun q =>
      let slopes := CrownNet.alphaSlopes make net.startSlopes (C q) x₀ r o steps step
      -- a step's gradient is the one at the slopes before it
      Json.arr ((slopes.zip (net.startSlopes :: slopes)).map fun (α, before) => Json.mkObj
        [("gradient", Json.arr (((make before).sweep (C q) x₀ r).2.map fun g =>
            aux_column dops g.1).toArray),
          ("slopes", Json.arr (α.map (aux_column dops)).toArray),
          ("lower", Json.str (dops.showExact
            ((make α).backwardBound (C q) x₀ r)))]).toArray).toArray)]

/-- `neuralNetwork.crownBounds`: the bounds of every ReLU layer's inputs, the given ones cut by
CROWN's (`CrownNet.tighten`). -/
def crownBoundsOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  if ← isCrownChain req then return ← chainBoundsOp dops req
  let op := "crownBounds"
  checkFields op req (["layers", "x", "r", "windows"] ++ ascentFields)
  let ⟨n, x₀⟩ ← parseVecDyn dops.readExact (← field req "x")
  let r ← parseVecFixed dops.readExact n (← field req "r")
  let ⟨_, net⟩ ← aux_build dops op false n (← arrField req "layers").toList
  let (steps, step, o) ← ascentOf dops op req
  let windows ← match fieldOpt req "windows" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw s!"{op}: `windows` must be true or false"
  pure [("layers", Json.arr ((net.tighten x₀ r o steps step windows).layerBounds.map
    fun (l, u) => Json.mkObj [("l", aux_column dops l), ("u", aux_column dops u)]).toArray)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

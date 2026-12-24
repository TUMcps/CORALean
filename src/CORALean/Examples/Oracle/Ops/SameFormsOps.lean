import CORALean.NN.Operations.CrownNetSameForm
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# The op `neuralNetwork.sameForms`: neurons that share their bounds

Per neuron after the linear `layers` (each `W`, `b`) the first neuron that is found to be the same
(`CrownNet.sameForm`): the layers above pick entries of a layer whose rows agree for both. Such
neurons have the same value for every input (`CrownNet.sameForm_traces`), so that the bounds of the
one are taken over as they are.

## Inputs
* `dops` – dtype operations
* `req` – request

## Output
* `same`, a neuron's number per neuron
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

/-- The chain of the linear layers from the one with `n` inputs on. -/
private def aux_build (dops : DtypeOps 𝕋) : (n : ℕ) → List Json →
    Except String (Σ k, CrownNet 𝕋 n k)
  | n, [] => pure ⟨n, .nil⟩
  | n, layer :: rest => do
    checkFields "sameForms" layer ["W", "b"]
    let ⟨m, W⟩ ← parseMatColsFixed dops.readExact n (← field layer "W")
    let b ← parseVecFixed dops.readExact m (← field layer "b")
    let ⟨k, tail⟩ ← aux_build dops m rest
    pure ⟨k, .linear W b tail⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The first neuron of the same form, per neuron. -/
def sameFormsOp (dops : DtypeOps 𝕋) (req : Json) : Resp := do
  let op := "sameForms"
  checkFields op req ["layers"]
  let layers := (← arrField req "layers").toList
  let some first := layers.head? | throw s!"{op}: no layers"
  let W ← parseMatDyn dops.readExact (← field first "W")
  let ⟨k, F⟩ ← aux_build dops W.c layers
  let same := (List.finRange k).map fun i =>
    (((List.finRange k).find? fun j => F.sameForm j i).getD i).val
  pure [("same", Lean.toJson same)]

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

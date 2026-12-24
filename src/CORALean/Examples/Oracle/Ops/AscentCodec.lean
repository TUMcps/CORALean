import CORALean.NN.Operations.CrownNetAlphaBound
import CORALean.Examples.Oracle.Ops.OpCommon
import CORALean.Examples.Oracle.Codec

/-!
# An ascent on slopes in a request

The fields `steps`, `step`, `beta1_pow`, `beta2_pow` and `adam_floor` of the ops that take Adam's
steps on the slopes of CROWN's lines. None is needed without steps; with them the powers of Adam's
constants must reach as far as the steps.

## Inputs
* none

## Output
* the names of the fields; the steps, Adam's step and constants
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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The fields of an ascent on the slopes. -/
def ascentFields : List String := ["steps", "step", "beta1_pow", "beta2_pow", "adam_floor"]

/-- An ascent of the request: its steps, Adam's step and numbers, none of them needed without
steps. -/
def ascentOf (dops : DtypeOps 𝕋) (op : String) (req : Json) :
    Except String (ℕ × 𝕋 × SetBasedNet.AdamOptions 𝕋) := do
  let list (name : String) : Except String (List 𝕋) := match fieldOpt req name with
    | none => pure []
    | some j => return List.ofFn (← parseVecDyn dops.readExact j).2
  let scalar (name : String) : Except String 𝕋 :=
    if (fieldOpt req name).isNone then pure FloatOps.zero
    else return ← dops.readExact name (← scalarField req name)
  let steps ← if (fieldOpt req "steps").isNone then pure 0 else natField req "steps"
  let o : SetBasedNet.AdamOptions 𝕋 := {
    beta1Pow := ← list "beta1_pow", beta2Pow := ← list "beta2_pow"
    adamFloor := ← scalar "adam_floor" }
  if o.beta1Pow.length < steps ∨ o.beta2Pow.length < steps then
    throw s!"{op}: `beta1_pow` and `beta2_pow` need a power per step, {steps}"
  pure (steps, ← scalar "step", o)

end CORALean.Oracle


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

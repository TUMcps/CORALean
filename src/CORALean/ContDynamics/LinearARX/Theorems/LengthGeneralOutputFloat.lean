module

public import CORALean.ContDynamics.LinearARX.Operations.GeneralOutputFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The general output model has the maps of every time point

## Inputs
* `sys` – ARX system
* `K` – number of time points

## Hypotheses
* none

## Conclusion
* there are as many maps as time points
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {q m p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

omit [SoundFloatArithmetic 𝕋] in
theorem LinearARX.length_generalOutputFloat (sys : LinearARX 𝕋 q m p) (K : ℕ) : -- --- CONCL ---
    (sys.generalOutputFloat K).length = K := by -- --- PROOF ---
  have h : ∀ k, (sys.step_mapsBefore K k).length = k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [LinearARX.step_mapsBefore, ih]
  rw [LinearARX.generalOutputFloat, List.length_reverse, h]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

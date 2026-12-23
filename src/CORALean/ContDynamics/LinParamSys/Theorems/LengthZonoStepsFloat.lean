module

public import CORALean.ContDynamics.LinParamSys.Operations.ZonoStepsFloat

@[expose] public section

/-!
# `LinParamSys.zonoStepsFloat` returns one entry per step

## Inputs
* `E` – transition over a step
* `P` – input solution of a step
* `ρ` – zonotope order
* `N` – number of steps
* `T` – initial set
* `R` – first window

## Hypotheses
* none

## Conclusion
* the list has `N` entries
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.length_zonoStepsFloat (E : Zonotope (Mat 𝕋 n n)) (P : Zonotope (Vec 𝕋 n))
    (ρ N : ℕ) (T R : Zonotope (Vec 𝕋 n)) :
    (LinParamSys.zonoStepsFloat E P ρ N T R).length = N := by
  induction N generalizing T R with
  | zero => rfl
  | succ N ih => simp [LinParamSys.zonoStepsFloat, ih]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

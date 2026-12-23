module

public import CORALean.ContDynamics.LinearSys.Definitions.StepSets
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbError
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The steps of a parametric system after the first, in floats

CORA's `post` of `linParamSys`: the window after `R` is `E R ⊕ P` to order `ρ`, with `E` a matrix
zonotope that holds the transition over a step and `P` a zonotope that holds what the inputs add in
it. The error box becomes generators first, as every step would widen a box by `|E|`. The sets at
the ends of the steps take the same step from the initial set.

## Inputs
* `E` – transition over a step
* `P` – input solution of a step
* `ρ` – zonotope order

## Output
* per number of steps, initial set and first window: the sets at the ends of the steps and over
  them
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The set after `R`: `E R ⊕ P` to order `ρ`. -/
@[step_of LinParamSys.zonoStepsFloat]
def LinParamSys.step_zonoNext (E : Zonotope (Mat 𝕋 n n)) (P : Zonotope (Vec 𝕋 n)) (ρ : ℕ)
    (R : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Reduce.reduce (Zonotope.absorbError
    (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R ⊞ P)) ρ


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `N` steps from the window `R` and the set `T` at its start: the window with the set at its end,
those of the step after it, and so on. -/
def LinParamSys.zonoStepsFloat (E : Zonotope (Mat 𝕋 n n)) (P : Zonotope (Vec 𝕋 n)) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 n) → List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))
  | 0, _, _ => []
  | N + 1, T, R =>
    let T' := LinParamSys.step_zonoNext E P ρ T
    ⟨T', R⟩ :: LinParamSys.zonoStepsFloat E P ρ N T' (LinParamSys.step_zonoNext E P ρ R)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

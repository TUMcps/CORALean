module

public import CORALean.ContDynamics.LinearSys.Definitions.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputRemainderEntrywiseFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputTermFloat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesNear

@[expose] public section

/-!
# The solution of a time-varying input in CORA.cpp's order

`Σᵢ Tᵢ V + [-Δt W, Δt W] V`: the stored terms applied one by one, every term with generators of its
own, and the remainder. The error box takes what the exact terms do beyond the stored ones.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `V` – input set

## Output
* zonotope of the input solution
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The images under the stored terms, summed in their order. -/
@[step_of LinearSys.particularTimeVaryingNear]
def LinearSys.step_seriesSum (sys : LinearSys 𝕋 n) (Δt : 𝕋) (T : ℕ → Mat 𝕋 n n)
    (V : Zonotope (Vec 𝕋 n)) : ℕ → Zonotope (Vec 𝕋 n)
  | 0 => Zonotope.mtimesNear (T 0) (MatExp.intervalInputTerm (Interval.point sys.A) Δt 0) V
  | i + 1 => (LinearSys.step_seriesSum sys Δt T V i).plus (Zonotope.mtimesNear (T (i + 1))
      (MatExp.intervalInputTerm (Interval.point sys.A) Δt (i + 1)) V) |>.materialise


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The terms applied to `V` plus the remainder. -/
def LinearSys.particularTimeVaryingNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ)
    (M : LinearSys.StepMatricesNear 𝕋 n) (V : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Plus.plus (LinearSys.step_seriesSum sys Δt M.T V η)
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) (MatExp.intervalInputRemainderEntrywise Δt M.W) V)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

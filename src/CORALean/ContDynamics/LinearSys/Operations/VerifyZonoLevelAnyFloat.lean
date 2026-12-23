module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelFloat
public import CORALean.ContDynamics.LinearSys.Operations.VerifyZonoLevelSubstepsFloat

@[expose] public section

/-!
# `LinearSys.verifyZonoLevelAnyFloat`, the enclosures of a step size of any norm

`LinearSys.verifyZonoLevelFloat`, and only where it refuses the step, `‖AΔt‖` being too large for
its series, `LinearSys.verifyZonoLevelSubstepsFloat`. So a step that the series take is unchanged.

## Inputs
* `A` – float system matrix
* `s` – positive float scales
* `u₀` – float box of the constant input
* `MU` – float box of the generators of the input
* `Δt` – float step size
* `full` – whether the correction matrix of the state is computed
* `speed` – whether the curvature is bounded from the speed

## Output
* the enclosures of `Δt`; none if neither is computed
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosures by the series, else from substeps. -/
def LinearSys.verifyZonoLevelAnyFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (u₀ : Interval (Mat 𝕋 n 1))
    (MU : Interval (Mat 𝕋 n p)) (Δt : 𝕋) (full speed : Bool) :
    Option (LinearSys.VerifyZonoLevel 𝕋 n p) :=
  match LinearSys.verifyZonoLevelFloat A s u₀ MU Δt full speed with
  | some L => some L
  | none => LinearSys.verifyZonoLevelSubstepsFloat A s u₀ MU Δt full speed

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

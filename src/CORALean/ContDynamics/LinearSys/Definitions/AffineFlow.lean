module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntegral

@[expose] public section

/-!
# The flow under a constant input

`e^{At} x₀ + ∫₀ᵗ e^{As} ds u₀`, the state after the time `t` from `x₀` under the constant input
`u₀`. It is not computable since the exponential is not.

## Inputs
* `sys` – linear system
* `x₀` – start state
* `u₀` – constant input
* `t` – time

## Output
* state after the time
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [Scalar 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The state after `t`; not computable since the exponential is not. -/
noncomputable def LinearSys.affineFlow (sys : LinearSys 𝕋 n) (x₀ u₀ : Vec ℝ n) (t : ℝ) : Vec ℝ n :=
  exp (t • Scalar.toRealMat sys.A) *ᵥ x₀ + Real.MatExp.expIntegral (Scalar.toRealMat sys.A) t *ᵥ u₀

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

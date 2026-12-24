module

public import CORALean.ContDynamics.LinearSys.Definitions.AffineFlow
public import CORALean.ContDynamics.LinearSys.Definitions.ReachStepNear
public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# What the sets of a step hold

The flow under the constant input plus anything the input reaches by the end of the step, over the
step and at its end.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `x₀` – start state
* `u₀` – constant input
* `V` – input set
* `k` – number of the step
* `r` – sets of the step

## Output
* whether the sets hold all of it
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sets of step `k` hold the flow plus the input's share. -/
def LinearSys.IsReachStepNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (x₀ u₀ : Vec ℝ n)
    (V : Set (Vec ℝ n)) (k : ℕ) (r : LinearSys.ReachStepNear 𝕋 n) : Prop :=
  ∀ w ∈ sys.inputReach (S := ExactSet) V ((k + 1 : ℕ) * toReal Δt),
    (∀ s, 0 ≤ s → s ≤ toReal Δt →
      sys.affineFlow x₀ u₀ (k * toReal Δt + s) + w ∈ r.Rti.toSet) ∧
    sys.affineFlow x₀ u₀ ((k + 1 : ℕ) * toReal Δt) + w ∈ r.Rtp.toSet

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

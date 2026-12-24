module

public import CORALean.ContDynamics.LinearSys.Definitions.AffineFlow
public import CORALean.ContDynamics.LinearSys.Definitions.ReachStateNear
public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# What the state of the propagation holds

After the step from `kΔt` to `(k+1)Δt` the homogeneous sets hold the flow under the constant input
up to a shift `d`, and the sum of the input solutions holds `d` plus everything the input reaches.
The shift is `0` for `standard`; the wrapping-free algorithm collects in it what the center of the
constant part leaves out.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `x₀` – start state
* `u₀` – constant input
* `V` – input set
* `wf` – whether the algorithm is wrapping-free
* `k` – number of the step
* `st` – state

## Output
* whether the state holds all of it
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

/-- The sets of the state hold the flow and the input's share after step `k`. -/
def LinearSys.IsReachStateNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (x₀ u₀ : Vec ℝ n)
    (V : Set (Vec ℝ n)) (wf : Bool) (k : ℕ) (st : LinearSys.ReachStateNear 𝕋 n) : Prop :=
  ∃ d τ : Vec ℝ n, (wf = false → d = 0) ∧
    (∀ s, 0 ≤ s → s ≤ toReal Δt →
      sys.affineFlow x₀ u₀ (k * toReal Δt + s) - d ∈ st.hom.toSet) ∧
    sys.affineFlow x₀ u₀ ((k + 1 : ℕ) * toReal Δt) - d ∈ st.homTp.toSet ∧
    (∀ w ∈ sys.inputReach (S := ExactSet) V (toReal Δt),
      exp ((k * toReal Δt) • Scalar.toRealMat sys.A) *ᵥ w ∈ st.aux.toSet) ∧
    (∀ w ∈ sys.inputReach (S := ExactSet) V ((k + 1 : ℕ) * toReal Δt), d + w ∈ st.par.toSet) ∧
    τ ∈ st.trans.toSet ∧
    exp (toReal Δt • Scalar.toRealMat sys.A) *ᵥ d
      + Real.MatExp.expIntegral (Scalar.toRealMat sys.A) (toReal Δt) *ᵥ u₀ = d + τ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

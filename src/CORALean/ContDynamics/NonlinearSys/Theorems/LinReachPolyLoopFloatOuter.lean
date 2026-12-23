module

public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyLoopFloatOuterOfLe

@[expose] public section

/-!
# One step of CORA's `linReach` from a polynomial zonotope holds every run of the real system

`linReachPolyLoopFloat_outer_of_le` at the length of the step.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `R` – start polynomial zonotope
* `abstrerr` – the last step's abstraction error
* `maxError` – largest admissible error, if any
* `order` – the order of equal exponent columns
* `tensor3` – the orders of the error at tensor order 3, if any

## Hypotheses
* `h` – model encloses system

## Conclusion
* a successful step encloses every run over the step and at its end, before and after reduction
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       13-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A successful step has a positive width, and every run of `sys` on `[0, Δt]` from `R` under
inputs in `U` is in `R(τ)` over the step and in `R(t₁)` at its end. -/
theorem NonlinearSys.FloatHessModel.Encloses.linReachPolyLoopFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {R : PolyZonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {maxError : Option (Vec 𝕋 n)}
    {order : ℕ → Array (Array ℕ) → Array ℕ} {tensor3 : Option (ℕ × ℕ)} : -- --- CONCL ---
    ∀ Rτ Rt err, (Rτ, Rt, err) ∈ fm.linReachPolyLoopFloat U options enlarge fuel R abstrerr
        maxError order tensor3 →
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ Rτ.toSet) ∧
          x (toReal options.Δt) ∈ Rt.toSet := by -- --- PROOF ---
  intro Rτ Rt err hP
  obtain ⟨hΔt, hout⟩ := h.linReachPolyLoopFloat_outer_of_le Rτ Rt err hP
  refine ⟨hΔt, fun {x u y} traj => ?_⟩
  obtain ⟨h1, h2⟩ := hout hΔt.le le_rfl traj
  exact ⟨h1, h2 rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

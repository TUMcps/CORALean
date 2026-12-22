module

public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachLoopFloatOuterOfLe

@[expose] public section

/-!
# One step of CORA's `linReach` with its error loop holds every run of the real system

`linReachLoopFloat_outer_of_le` at the length of the step: every run over the whole step is in the
time-interval set, and at its end in the end set. No region is checked, and nothing beyond
`Encloses` is assumed.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the error
* `fuel` – iteration bound
* `R` – start zonotope
* `abstrerr` – the last step's abstraction error
* `maxError` – largest admissible error, if any
* `step` – linear step

## Hypotheses
* `h` – model encloses system

## Conclusion
* a successful step encloses every run over the step and at its end
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       12-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A successful step has a positive width, and every run of `sys` on `[0, Δt]` from `R` under
inputs in `U` is in `R(τ)` over the step and in `R(t₁)` at its end. -/
theorem NonlinearSys.FloatHessModel.Encloses.linReachLoopFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)} {options : LinearSys.ReachFloatOptions 𝕋} {enlarge : 𝕋} {fuel : ℕ}
    {R : Zonotope (Vec 𝕋 n)} {abstrerr : Vec 𝕋 n} {maxError : Option (Vec 𝕋 n)}
    {step : NonlinearSys.LinearStep} : -- --- CONCL ---
    ∀ Rτ Rt err, (Rτ, Rt, err) ∈ fm.linReachLoopFloat U options enlarge fuel R abstrerr maxError
        step →
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ Rτ.toSet) ∧
          x (toReal options.Δt) ∈ Rt.toSet := by -- --- PROOF ---
  intro Rτ Rt err hP
  obtain ⟨hΔt, hout⟩ := h.linReachLoopFloat_outer_of_le Rτ Rt err hP
  refine ⟨hΔt, fun {x u y} traj => ?_⟩
  obtain ⟨h1, h2⟩ := hout hΔt.le le_rfl traj
  exact ⟨h1, h2 rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

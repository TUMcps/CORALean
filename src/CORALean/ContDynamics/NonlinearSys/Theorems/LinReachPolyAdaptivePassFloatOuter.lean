module

public import CORALean.ContDynamics.NonlinearSys.Theorems.LinReachPolyAdaptivePassFloatOuterOfLe

@[expose] public section

/-!
# One pass of CORA's poly-adaptive step holds every run of the real system

`linReachPolyAdaptivePassFloat_outer_of_le` at the length of the pass.

## Inputs
* `fm` – float Hessian model
* `sys` – system
* `U` – input zonotope
* `options` – reachability options
* `enlarge` – enlargement of the admissible error
* `redFactor` – reduction factor
* `p` – square root precision
* `fuel` – iteration bound
* `R` – start polynomial zonotope
* `errorAdm` – initial admissible error

## Hypotheses
* `h` – model encloses system

## Conclusion
* a successful pass has a positive width and encloses every run over its window and at its end
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A successful pass has a positive width, and every run of `sys` on `[0, Δt]` from `R` under
inputs in `U` is in `Rti` over the pass and in `Rtp` at its end. -/
theorem NonlinearSys.FloatHessModel.Encloses.linReachPolyAdaptivePassFloat_outer
    {fm : NonlinearSys.FloatHessModel 𝕋 n m} {sys : NonlinearSys n m} (h : fm.Encloses sys)
    {U : Zonotope (Vec 𝕋 m)}
    {options : LinearSys.ReachFloatOptions 𝕋} {enlarge redFactor : 𝕋} {p fuel : ℕ}
    {R : PolyZonotope (Vec 𝕋 n)} {errorAdm : Vec 𝕋 n} : -- --- CONCL ---
    ∀ P ∈ fm.linReachPolyAdaptivePassFloat U options enlarge redFactor p fuel R errorAdm,
      0 < toReal options.Δt ∧ ∀ {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ m} {y : ℝ → Vec ℝ sys.q},
        sys.IsTrajectory (S := ExactSet) (Set.Icc 0 (toReal options.Δt)) R.toSet U.toSet x u y →
        (∀ t ∈ Set.Icc 0 (toReal options.Δt), x t ∈ P.Rti.toSet) ∧
          x (toReal options.Δt) ∈ P.Rtp.toSet := by -- --- PROOF ---
  intro P hP
  obtain ⟨hΔt, hout⟩ := h.linReachPolyAdaptivePassFloat_outer_of_le P hP
  refine ⟨hΔt, fun {x u y} traj => ?_⟩
  obtain ⟨h1, h2⟩ := hout hΔt.le le_rfl traj
  exact ⟨h1, h2 rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

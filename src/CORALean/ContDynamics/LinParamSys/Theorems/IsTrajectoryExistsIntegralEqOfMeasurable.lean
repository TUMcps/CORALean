module

public import CORALean.ContDynamics.LinParamSys.LinParamSys
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulVec
public import CORALean.ContSet.Interval.Real.Instances
public import CORALean.ContDynamics.LinParamSys.Theorems.IsTrajectoryExistsMeasurableParam
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# A time-varying run with an input solves the integral equation, measurably

`IsCanonicalTrajectory.exists_integral_eq` with an input: `x(s) = x(0) + ∫₀ˢ Â(σ) x(σ) + u(σ) dσ`
over the window, at a parameter `Â` inside the compact parameter set with entries integrable over
every window — `IsCanonicalTrajectory.exists_measurable_param`'s, equal to `A` almost
everywhere on the window, which the integral does not see. The input is already
measurable, by `IsCanonicalTrajectory.meas`, so nothing is asked of it here.

## Inputs
* `sys` – system
* `T` – time set
* `R₀` – initial set
* `U` – input set
* `x` – trajectory
* `u` – input signal
* `A` – matrix signal
* `t` – time

## Hypotheses
* `hcpt` – parameter set compact
* `traj` – time-varying trajectory
* `ht` – time nonnegative
* `hT` – window lies in the time set

## Conclusion
* a parameter in the set with integrable entries solves the integral equation with input
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       02-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike MeasureTheory

variable {n : ℕ}
variable {𝕄 : ℕ → ℕ → Type} [∀ m n, ContSetLike (𝕄 m n) (Mat ℝ m n)]
variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A measurable parameter inside a compact set is integrable over every window. -/
private theorem aux_param_intervalIntegrable {K : Set (Mat ℝ n n)} (hK : IsCompact K)
    {A : ℝ → Mat ℝ n n} (hA : ∀ i j, Measurable fun s => A s i j) (hAK : ∀ s, A s ∈ K)
    (i j : Fin n) (a b : ℝ) : -- --- CONCL ---
    IntervalIntegrable (fun s => A s i j) volume a b := by -- --- PROOF ---
  obtain ⟨C, hC⟩ := (hK.image (continuous_id.matrix_elem i j)).isBounded.exists_norm_le
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
    (hA i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => hC _ ⟨A s, hAK s, rfl⟩)


-- =======================================  MAIN THEOREM  ======================================= --

/-- A run over `[0, t]` with an input solves the integral equation at a
parameter inside the set with integrable entries. -/
theorem LinParamSys.IsCanonicalTrajectory.exists_integral_eq_of_measurable
    {sys : LinParamSys 𝕄 n} (hcpt : IsCompact (toSet sys.A)) {T : Set ℝ} {R₀ U : S n}
    {x u : ℝ → Vec ℝ n} {A : ℝ → Mat ℝ n n}
    (traj : sys.IsCanonicalTrajectory T R₀ U x u A) {t : ℝ} (ht : 0 ≤ t)
    (hT : Set.Icc 0 t ⊆ T) : -- --- CONCL ---
    ∃ Â : ℝ → Mat ℝ n n,
      (∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b) ∧
      (∀ s, Â s ∈ toSet sys.A) ∧
      ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ σ in (0:ℝ)..s, (Â σ *ᵥ x σ + u σ) := by -- --- PROOF ---
  obtain ⟨Â, hÂm, hÂB, hae⟩ := traj.exists_measurable_param hcpt.isClosed ht hT
  refine ⟨Â, aux_param_intervalIntegrable hcpt hÂm hÂB, hÂB, fun s hs => ?_⟩
  rw [traj.flow s (hT hs)]
  congr 1
  -- the two integrands agree off the null set where `Â ≠ A`
  have hae' : ∀ᵐ σ, σ ∈ Set.Icc 0 t → Â σ = A σ := (ae_restrict_iff' measurableSet_Icc).mp hae
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae'] with σ h1 hσ
  rw [Set.uIoc_of_le hs.1] at hσ
  rw [h1 ⟨hσ.1.le, hσ.2.trans hs.2⟩]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

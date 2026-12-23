module

public import CORALean.ContSet.Interval.Real.Theorems.IsCompactMat
public import CORALean.ContDynamics.LinParamSys.Theorems.IsTrajectoryExistsMeasurableParam
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulVec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# An input-free time-varying run solves the integral equation

`x(s) = x(0) + ∫₀ˢ Â(σ) x(σ) dσ` over the window, at a parameter `Â` inside the
box whose entries are integrable over every window — the form the Peano–Baker
expansion (`MatExp.norm_sub_peanoBakerSum_le`) takes.

`IsCanonicalTrajectory.exists_measurable_param` supplies `Â`, measurable, inside the box at
every instant and equal to `A` almost everywhere on the window; inside the box its
entries are bounded, hence integrable; and the flow, an integral, does not see
the null set where the two differ, nor the endpoint where the input may not vanish.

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
* `traj` – time-varying trajectory
* `ht` – time nonnegative
* `hT` – window lies in the time set
* `hu` – input vanishes on the window

## Conclusion
* a parameter in the box with integrable entries solves the integral equation
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       02-October-2026
-- Last update:   10-October-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Real
open Matrix ContSet ContSetLike MeasureTheory

variable {n : ℕ}
variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A measurable parameter inside a box is integrable over every window. -/
private theorem aux_intervalIntegrable_param {B : Interval (Mat ℝ n n)} {A : ℝ → Mat ℝ n n}
    (hA : ∀ i j, Measurable fun s => A s i j) (hAB : ∀ s, A s ∈ B.toSet) (i j : Fin n)
    (a b : ℝ) : -- --- CONCL ---
    IntervalIntegrable (fun s => A s i j) volume a b := by -- --- PROOF ---
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := |B.inf i j| + |B.sup i j|)
    measure_Ioc_lt_top.ne (hA i j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  -- an entry between two endpoints is bounded by the sum of their absolute values
  have h := Interval.mem_mat_iff.mp (hAB s) i j
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (B.inf i j), abs_nonneg (B.sup i j)]
  · linarith [le_abs_self (B.sup i j), abs_nonneg (B.inf i j)]


-- =======================================  MAIN THEOREM  ======================================= --

/-- An input-free run over `[0, t]` solves the integral equation at a parameter
inside the box with integrable entries. -/
theorem LinParamSys.IsCanonicalTrajectory.exists_integral_eq {sys : LinParamSys ℐ n} {T : Set ℝ}
    {R₀ U : S n} {x u : ℝ → Vec ℝ n} {A : ℝ → Mat ℝ n n}
        (traj : sys.IsCanonicalTrajectory T R₀ U x u A)
    {t : ℝ} (ht : 0 ≤ t) (hT : Set.Icc 0 t ⊆ T) (hu : ∀ s ∈ Set.Ico 0 t, u s = 0) : -- --- CONCL ---
    ∃ Â : ℝ → Mat ℝ n n,
      (∀ i j a b, IntervalIntegrable (fun s => Â s i j) volume a b) ∧
      (∀ s, Â s ∈ toSet sys.A) ∧
      ∀ s ∈ Set.Icc 0 t, x s = x 0 + ∫ σ in (0:ℝ)..s, Â σ *ᵥ x σ := by -- --- PROOF ---
  obtain ⟨Â, hÂm, hÂB, hae⟩ :=
    traj.exists_measurable_param (Interval.isCompact_toSet_mat _).isClosed ht hT
  refine ⟨Â, aux_intervalIntegrable_param hÂm hÂB, hÂB, fun s hs => ?_⟩
  rw [traj.flow s (hT hs)]
  congr 1
  -- the two integrands agree off `t` and off the null set where `Â ≠ A`
  have hae' : ∀ᵐ σ, σ ∈ Set.Icc 0 t → Â σ = A σ := (ae_restrict_iff' measurableSet_Icc).mp hae
  have hne : ∀ᵐ σ : ℝ, σ ∉ ({t} : Set ℝ) := (Set.countable_singleton t).ae_notMem volume
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae', hne] with σ h1 h2 hσ
  rw [Set.uIoc_of_le hs.1] at hσ
  have hσt : σ ∈ Set.Icc 0 t := ⟨hσ.1.le, hσ.2.trans hs.2⟩
  rw [hu σ ⟨hσt.1, lt_of_le_of_ne hσt.2 h2⟩, add_zero, h1 hσt]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

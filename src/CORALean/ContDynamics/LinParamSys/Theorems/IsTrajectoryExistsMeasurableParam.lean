module

public import CORALean.ContDynamics.LinParamSys.LinParamSys
public import CORALean.ContSet.Interval.Real.Instances
public import CORALean.ContSet.Interval.Real.Theorems.MemMat
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# A time-varying run is driven by a measurable member of a closed parameter set

`IsCanonicalTrajectory.measParam` makes `t ↦ A t` measurable on `T`, almost everywhere and only
there; the Peano–Baker expansion (`MatExp.norm_sub_peanoBakerSum_le`) wants a parameter measurable
everywhere and inside the parameter set at every instant. This supplies one equal to `A` almost
everywhere on the window, so the flow, an integral, cannot tell the two apart: a measurable
representative, and the member `A 0` where it leaves the closed set, on a null set.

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
* `hcl` – parameter set closed
* `traj` – time-varying trajectory
* `ht` – time nonnegative
* `hT` – window lies in the time set

## Conclusion
* a measurable parameter inside the set agrees with `A` almost everywhere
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


-- =======================================  MAIN THEOREM  ======================================= --

/-- A run over `[0, t]` agrees almost everywhere there with a parameter that is
measurable and inside the parameter set at every instant. -/
theorem LinParamSys.IsCanonicalTrajectory.exists_measurable_param {sys : LinParamSys 𝕄 n}
    (hcl : IsClosed (toSet sys.A)) {T : Set ℝ}
    {R₀ U : S n} {x u : ℝ → Vec ℝ n} {A : ℝ → Mat ℝ n n}
        (traj : sys.IsCanonicalTrajectory T R₀ U x u A)
    {t : ℝ} (ht : 0 ≤ t) (hT : Set.Icc 0 t ⊆ T) : -- --- CONCL ---
    ∃ Â : ℝ → Mat ℝ n n, (∀ i j, Measurable fun s => Â s i j) ∧
      (∀ s, Â s ∈ toSet sys.A) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), Â s = A s := by -- --- PROOF ---
  classical
  have h0 : (0:ℝ) ∈ T := hT ⟨le_rfl, ht⟩
  have hA : AEStronglyMeasurable A (volume.restrict (Set.Icc 0 t)) :=
    traj.measParam.mono_measure (Measure.restrict_mono hT le_rfl)
  -- a measurable representative, with values in the set but for a null set
  set G : ℝ → Mat ℝ n n := hA.mk A with hG
  have hGs : StronglyMeasurable G := hA.stronglyMeasurable_mk
  have hGm : ∀ i j, Measurable fun s => G s i j := fun i j =>
    ((continuous_id.matrix_elem i j).comp_stronglyMeasurable hGs).measurable
  set E : Set ℝ := {s | G s ∈ toSet sys.A} with hE
  have hEm : MeasurableSet E := by
    letI : MeasurableSpace (Mat ℝ n n) := borel _
    haveI : BorelSpace (Mat ℝ n n) := ⟨rfl⟩
    haveI : TopologicalSpace.PseudoMetrizableSpace (Mat ℝ n n) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
    exact hGs.measurable hcl.measurableSet
  refine ⟨fun s => if s ∈ E then G s else A 0, fun i j => ?_, fun s => ?_, ?_⟩
  · -- measurable: a measurable choice between a representative and a constant
    have hite : (fun s => (if s ∈ E then G s else A 0) i j)
        = fun s => if s ∈ E then G s i j else A 0 i j :=
      funext fun s => by split_ifs <;> rfl
    rw [hite]
    exact Measurable.ite hEm (hGm i j) measurable_const
  · by_cases hs : s ∈ E
    · show (if s ∈ E then G s else A 0) ∈ toSet sys.A
      rw [if_pos hs]; exact hs
    · show (if s ∈ E then G s else A 0) ∈ toSet sys.A
      rw [if_neg hs]; exact traj.param 0 h0
  · -- almost every instant of the window has the representative right
    filter_upwards [hA.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hsE : s ∈ E := by
      show hA.mk A s ∈ toSet sys.A
      rw [← hs]
      exact traj.param s (hT hsI)
    simp only [if_pos hsE]
    exact hs.symm

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.Definitions.IsFlow
public import CORALean.ContDynamics.LinearSys.Theorems.ClosedFormContinuousOn
public import CORALean.ContDynamics.LinearSys.Theorems.ClosedFormFlow
public import CORALean.ContDynamics.LinearSys.Theorems.ClosedFormZero
public import CORALean.ContDynamics.LinearSys.Theorems.EqClosedFormOfFlow

@[expose] public section

/-!
# A flow of a linear system goes on

A flow of `ẋ = A x + v`, `v ∈ V`, on `[0, T]` is the start of one on any longer interval: the input
is held at its value at `0` after `T`, and the closed form solves the equation for any bounded
measurable input. A nonlinear flow has no such extension.

## Inputs
* `sys` – linear system
* `V` – input set in the state space
* `T` – length
* `x` – flow
* `T'` – longer length

## Hypotheses
* `hV` – the input set is bounded
* `hT` – the length is not negative
* `hx` – `x` is a flow on `[0, T]`
* `hTT` – `T'` is not shorter

## Conclusion
* a flow on `[0, T']` agrees with `x` on `[0, T]`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSetLike Scalar MeasureTheory intervalIntegral

variable {𝕋 : Type} [Scalar 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A flow on `[0, T]` is the start of a flow on `[0, T']`. -/
theorem LinearSys.IsFlow.extend {sys : LinearSys 𝕋 n} {V : Set (Vec ℝ n)}
    (hV : Bornology.IsBounded V) {T : ℝ} (hT : 0 ≤ T) {x : ℝ → Vec ℝ n} (hx : sys.IsFlow V T x)
    {T' : ℝ} (hTT : T ≤ T') : -- --- CONCL ---
    ∃ x', sys.IsFlow V T' x' ∧ ∀ t ∈ Set.Icc 0 T, x' t = x t := by -- --- PROOF ---
  obtain ⟨v, traj⟩ := hx
  -- the input, held at its first value after `T`
  set v' : ℝ → Vec ℝ n := (Set.Icc 0 T).piecewise v (fun _ => v 0) with hv'
  have hin : ∀ s ∈ Set.Icc (0 : ℝ) T', v' s ∈ (V : ExactSet n) := by
    intro s hs
    by_cases h : s ∈ Set.Icc 0 T
    · rw [hv', Set.piecewise_eq_of_mem _ _ _ h]; exact traj.input s h
    · rw [hv', Set.piecewise_eq_of_notMem _ _ _ h]; exact traj.input 0 ⟨le_rfl, hT⟩
  have hmeas : AEStronglyMeasurable v' (volume.restrict (Set.Icc 0 T')) := by
    refine (AEStronglyMeasurable.piecewise (μ := volume) measurableSet_Icc traj.meas
      aestronglyMeasurable_const).mono_measure Measure.restrict_le_self
  have hT' : 0 ≤ T' := hT.trans hTT
  have hb : Bornology.IsBounded (toSet (V : ExactSet n)) := hV
  refine ⟨sys.closedForm (x 0) v', ⟨v', ?_, hin, hmeas,
    sys.closedForm_continuousOn (S := ExactSet) (x 0) hT' hb hin hmeas,
    fun τ hτ => sys.closedForm_flow (S := ExactSet) (x 0) hT' hb hin hmeas hτ⟩, fun t ht => ?_⟩
  · exact Set.mem_singleton _
  · -- the closed form of `x` reads the input before `T` only
    rw [sys.eq_closedForm_of_flow (S := ExactSet) hT hb traj.input traj.meas traj.cont traj.flow ht]
    unfold LinearSys.closedForm
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [hv', Set.piecewise_eq_of_mem _ _ _ hs']

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Tensor
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A linear run is the exponential of its state plus a run from the origin

Superposition from any time `a` on: `x(a + s) = e^{s M} x(a) + z(s)`, where `z` starts in the
origin and has the same input.

## Inputs
* `M` – matrix
* `w` – input signal
* `x` – run
* `H` – horizon
* `a` – start of the window
* `d` – length of the window

## Hypotheses
* `hw` – input integrable
* `hxc` – run continuous
* `hx` – run solves the equation
* `ha` – start not negative
* `hd` – length not negative
* `hH` – window within the horizon

## Conclusion
* the run from the origin and the sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix NormedSpace MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.exists_run_from_zero (M : Mat ℝ n n) {w x : ℝ → Vec ℝ n} {H a d : ℝ}
    (hw : ∀ b e, IntervalIntegrable w volume b e) (hxc : ContinuousOn x (Set.Icc 0 H))
    (hx : ∀ s ∈ Set.Icc 0 H, x s = x 0 + ∫ σ in (0:ℝ)..s, (M *ᵥ x σ + w σ))
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hH : a + d ≤ H) : -- --- CONCL ---
    ∃ z : ℝ → Vec ℝ n, ContinuousOn z (Set.Icc 0 d) ∧
      (∀ s ∈ Set.Icc 0 d, z s = ∫ σ in (0:ℝ)..s, (M *ᵥ z σ + w (a + σ))) ∧
      ∀ s ∈ Set.Icc 0 d, x (a + s) = exp (s • M) *ᵥ x a + z s := by -- --- PROOF ---
  have hmul : Continuous fun v : Vec ℝ n => M *ᵥ v :=
    (Matrix.mulVecLin M).continuous_of_finiteDimensional
  -- 1. the exponential solves the equation without an input
  set e : ℝ → Vec ℝ n := fun s => exp (s • M) *ᵥ x a with he
  have hder : ∀ s, HasDerivAt e (M *ᵥ e s) s := by
    intro s
    let L : Mat ℝ n n →ₗ[ℝ] Vec ℝ n :=
      { toFun := fun N => N *ᵥ x a
        map_add' := fun N K => Matrix.add_mulVec N K _
        map_smul' := fun c N => by rw [Matrix.smul_mulVec, RingHom.id_apply] }
    have h : HasDerivAt e ((LinearMap.toContinuousLinearMap L) (M * exp (s • M))) s :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M s)
    refine h.congr_deriv ?_
    show (M * exp (s • M)) *ᵥ x a = _
    rw [he, Matrix.mulVec_mulVec]
  have hec : Continuous e := continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt
  have hee : ∀ s, e s = x a + ∫ σ in (0:ℝ)..s, M *ᵥ e σ := by
    intro s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hder σ)
      ((hmul.comp hec).intervalIntegrable _ _)]
    simp [he]
  -- 2. the run from `a` on
  have hsub : ∀ s ∈ Set.Icc 0 d, a + s ∈ Set.Icc 0 H := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint : ∀ b ∈ Set.Icc 0 H, IntervalIntegrable (fun σ => M *ᵥ x σ + w σ) volume 0 b := by
    intro b hb
    refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_) (hw _ _)
    rw [Set.uIcc_of_le hb.1]
    exact (hmul.comp_continuousOn hxc).mono (Set.Icc_subset_Icc_right hb.2)
  have hxa : ∀ s ∈ Set.Icc 0 d,
      x (a + s) = x a + ∫ σ in (0:ℝ)..s, (M *ᵥ x (a + σ) + w (a + σ)) := by
    intro s hs
    have ha' : a ∈ Set.Icc 0 H := ⟨ha, by linarith⟩
    have h1 := hint a ha'
    have h2 := hint (a + s) (hsub s hs)
    rw [intervalIntegral.integral_comp_add_left (fun σ => M *ᵥ x σ + w σ) a, add_zero,
      hx a ha', hx (a + s) (hsub s hs),
      ← intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2), add_assoc]
  have hxac : ContinuousOn (fun s => x (a + s)) (Set.Icc 0 d) :=
    hxc.comp (by fun_prop) fun s hs => hsub s hs
  -- 3. the difference
  refine ⟨fun s => x (a + s) - e s, hxac.sub hec.continuousOn, fun s hs => ?_,
    fun s _ => (add_sub_cancel _ _).symm⟩
  have hi1 : IntervalIntegrable (fun σ => M *ᵥ x (a + σ) + w (a + σ)) volume 0 s := by
    refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_)
      (by simpa using (hw (a + 0) (a + s)).comp_add_left a)
    rw [Set.uIcc_of_le hs.1]
    exact (hmul.comp_continuousOn hxac).mono (Set.Icc_subset_Icc_right hs.2)
  show x (a + s) - e s = _
  have hi2 : IntervalIntegrable (fun σ => M *ᵥ e σ) volume 0 s :=
    (hmul.comp hec).intervalIntegrable _ _
  rw [hxa s hs, hee s, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [Matrix.mulVec_sub]
  abel

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

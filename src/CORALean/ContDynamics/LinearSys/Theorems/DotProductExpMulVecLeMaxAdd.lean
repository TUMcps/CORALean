module

public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.NormExpSmulLe
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# A linear function along the flow bends little

`a · e^{σA} w` over `0 ≤ σ ≤ h` exceeds the larger of its two ends by at most `h²/8` times a bound
of its second derivative `a · A² e^{σA} w`.

## Inputs
* `A` – system matrix
* `a` – linear function
* `w` – start of the flow
* `h` – length of the time interval
* `σ` – time

## Hypotheses
* `hσ` – the time lies in the interval

## Conclusion
* the value is at most the larger end plus the bend
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix NormedSpace Set

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A function with a second derivative of at least `-M` on `[0, h]` is below its larger end plus
`M h²/8`. -/
private theorem aux_chord {f f' f'' : ℝ → ℝ} {h M σ : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hM : ∀ x ∈ Icc 0 h, -M ≤ f'' x) (hM0 : 0 ≤ M)
    (hσ : σ ∈ Icc 0 h) : -- --- CONCL ---
    f σ ≤ max (f 0) (f h) + h ^ 2 / 8 * M := by -- --- PROOF ---
  -- `f + M x²/2` is convex
  have hd : ∀ x, HasDerivAt (fun y => f y + M / 2 * y ^ 2) (f' x + M * x) x := fun x =>
    ((hf x).add ((hasDerivAt_pow 2 x).const_mul (M / 2))).congr_deriv (by push_cast; ring)
  have hd' : ∀ x, HasDerivAt (fun y => f' y + M * y) (f'' x + M) x := fun x =>
    ((hf' x).add ((hasDerivAt_id x).const_mul M)).congr_deriv (by ring)
  have hconv : ConvexOn ℝ (Icc 0 h) fun y => f y + M / 2 * y ^ 2 :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 h)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => (hd' x).hasDerivWithinAt)
      fun x hx => by linarith [hM x (interior_subset hx)]
  rcases eq_or_lt_of_le (hσ.1.trans hσ.2) with h0 | h0
  · -- an interval of one point
    have : σ = 0 := le_antisymm (h0 ▸ hσ.2) hσ.1
    rw [this, ← h0]
    simp
  -- the time as a combination of the ends
  set s := σ / h with hs
  have hs0 : 0 ≤ s := div_nonneg hσ.1 h0.le
  have hs1 : s ≤ 1 := (div_le_one h0).mpr hσ.2
  have hsh : s * h = σ := div_mul_cancel₀ _ h0.ne'
  have key := hconv.2 (left_mem_Icc.mpr h0.le) (right_mem_Icc.mpr h0.le)
    (sub_nonneg.mpr hs1) hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hsh] at key
  have h1 : (1 - s) * f 0 + s * f h ≤ max (f 0) (f h) := by
    nlinarith [le_max_left (f 0) (f h), le_max_right (f 0) (f h),
      mul_le_mul_of_nonneg_left (le_max_left (f 0) (f h)) (sub_nonneg.mpr hs1),
      mul_le_mul_of_nonneg_left (le_max_right (f 0) (f h)) hs0]
  have h2 : M / 2 * (s * h ^ 2 - σ ^ 2) ≤ h ^ 2 / 8 * M := by
    rw [← hsh]
    nlinarith [mul_nonneg hM0 (sq_nonneg (h * (s - 1 / 2)))]
  nlinarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem dotProduct_exp_mulVec_le_max_add (A : Mat ℝ n n) (a w : Vec ℝ n) {h σ : ℝ}
    (hσ : σ ∈ Icc 0 h) : -- --- CONCL ---
    a ⬝ᵥ (exp (σ • A) *ᵥ w) ≤ max (a ⬝ᵥ w) (a ⬝ᵥ (exp (h • A) *ᵥ w))
      + h ^ 2 / 8 * ((∑ j, |a j|) * (‖A‖ ^ 2 * Real.exp (h * ‖A‖) * ‖w‖)) := by -- --- PROOF ---
  -- the derivatives of `a · B e^{σA} w`
  have hder : ∀ (B : Mat ℝ n n) (x : ℝ), HasDerivAt (fun s : ℝ => a ⬝ᵥ ((B * exp (s • A)) *ᵥ w))
      (a ⬝ᵥ ((B * A * exp (x • A)) *ᵥ w)) x := by
    intro B x
    have h1 : HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (x • A)) x :=
      hasDerivAt_exp_smul_const' A x
    -- a linear function of the matrix
    let L : Mat ℝ n n →ₗ[ℝ] ℝ :=
      { toFun := fun X => a ⬝ᵥ ((B * X) *ᵥ w)
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun r X => by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have h2 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x h1
    rw [Matrix.mul_assoc]
    exact h2
  have h1 : ∀ x, HasDerivAt (fun s : ℝ => a ⬝ᵥ (exp (s • A) *ᵥ w))
      (a ⬝ᵥ ((A * exp (x • A)) *ᵥ w)) x := fun x => by simpa using hder 1 x
  -- the second derivative
  have hbound : ∀ x ∈ Icc 0 h, |a ⬝ᵥ ((A * A * exp (x • A)) *ᵥ w)|
      ≤ (∑ j, |a j|) * (‖A‖ ^ 2 * Real.exp (h * ‖A‖) * ‖w‖) := by
    intro x hx
    have h2 : ‖(A * A * exp (x • A)) *ᵥ w‖ ≤ ‖A‖ ^ 2 * Real.exp (h * ‖A‖) * ‖w‖ := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · rw [pow_two]; exact norm_mul_le _ _
      · refine (CORALean.Real.MatExp.norm_exp_smul_le A hx.1).trans (Real.exp_le_exp.mpr ?_)
        exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans h2) (abs_nonneg _)
  have key := aux_chord h1 (hder A) (fun x hx => (abs_le.mp (hbound x hx)).1)
    (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) hσ
  simpa using key

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputRemainderEntrywiseFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsPowEntryLeAbsMatPow
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntegralSubSumMemAdaptiveRemainder
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.HasSumExpRemainderMatEntry
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The tail of the integral of the exponential in the float remainder

`∫₀ʳ e^{As} ds` minus its Taylor sum through the order `η` lies in the box `[-r W, r W]`, rounded
outward, where `W` bounds the exact remainder of the exponential entry by entry.

## Inputs
* `A` – state matrix
* `r` – step size
* `η` – order
* `W` – bound of the remainder

## Hypotheses
* `hr` – positive step size
* `hW` – `W` bounds the exact remainder

## Conclusion
* tail in the float box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic Matrix NormedSpace

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expIntegral_sub_sum_mem_intervalInputRemainderEntrywise (A : Mat ℝ n n) {r : 𝕋}
    {η : ℕ} (hr : 0 < toReal r) {W : Mat 𝕋 n n}
    (hW : ∀ j k, Real.MatExp.expRemainderMat A (toReal r) η j k ≤ toReal (W j k)) : -- --- CONCL ---
    Real.MatExp.expIntegral A (toReal r)
        - ∑ i ∈ Finset.range (η + 1), Real.MatExp.particularCoeff A (toReal r) i
      ∈ (MatExp.intervalInputRemainderEntrywise r W).toSet := by -- --- PROOF ---
  have hR := Real.MatExp.expIntegral_sub_sum_mem_adaptiveRemainder A hr.le η
  refine Interval.mem_mat_iff.2 fun i j => ?_
  obtain ⟨h1, h2⟩ := Real.Interval.mem_mat_iff.1 hR i j
  simp only [Real.MatExp.adaptiveRemainder] at h1 h2
  -- the exact remainder is nonnegative, so its magnitude is bounded too
  have h0 : |Real.MatExp.expRemainderMat A (toReal r) η i j| ≤ toReal (W i j) := by
    rw [abs_of_nonneg]; exact hW i j
    refine (Real.MatExp.hasSum_expRemainderMat_entry _ (toReal r) η i j).nonneg fun k => ?_
    have hP : 0 ≤ ((Real.MatExp.absMat A) ^ (k + (η + 1))) i j :=
      le_trans (abs_nonneg _) (Real.abs_pow_entry_le_absMat_pow_entry _ _ i j)
    rw [Matrix.smul_apply, smul_eq_mul]
    have := hr.le
    positivity
  have h3 := (mul_le_mul_of_nonneg_left h0 hr.le).trans (mul_le_mulUp r (W i j))
  simp only [MatExp.intervalInputRemainderEntrywise, toReal_neg]
  constructor <;> linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

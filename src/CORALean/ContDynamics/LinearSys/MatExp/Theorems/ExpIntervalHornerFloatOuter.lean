module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalHornerFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalInvNatFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSeriesRemainderFloatBound
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# CORA.cpp's interval Horner scheme encloses the exponential

The innermost `i + 1` brackets at a matrix of the box are
`∑_{k ≤ i+1} (N-i-1)! / (N-i-1+k)! M^k`, and all `N` of them are the Taylor sum.

## Inputs
* `A` – interval matrix
* `N` – order of the series

## Hypotheses
* none

## Conclusion
* the exponential of every matrix of `A` lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expIntervalHorner_outer (A : Interval (Mat 𝕋 n n)) (N : ℕ) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalHorner A N, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.toSet := by -- --- PROOF ---
  intro E hE M hM
  unfold MatExp.expIntervalHorner at hE
  split_ifs at hE with hN hc
  · exact absurd hE (by simp)
  · exact absurd hE (by simp)
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hE
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_range] at hc
  have hpos : ∀ k, 1 ≤ k → k ≤ N → 0 < toReal (nsmulDown k (one : 𝕋)) := fun k h1 hk => by
    have h := SoundFloatArithmetic.toReal_lt_of_ltStrict (hc (k - 1) (by omega))
    rwa [toReal_zero, show k - 1 + 1 = k by omega] at h
  have h1 : (1 : Mat ℝ n n) ∈ (Interval.point (diagonalBlock fun _ => (one : 𝕋))).toSet := by
    have e : (1 : Mat ℝ n n) = toRealMat (diagonalBlock fun _ => (one : 𝕋)) := by
      funext i j
      simp [toRealMat, diagonalBlock, Matrix.one_apply, apply_ite toReal, toReal_one,
        toReal_zero]
    rw [e]
    exact Interval.mem_point _
  -- the brackets from the inside
  have hb : ∀ i < N, (∑ k ∈ Finset.range (i + 2),
      (((N - i - 1).factorial : ℝ) / ((N - i - 1 + k).factorial : ℝ)) • M ^ k)
        ∈ (MatExp.step_horner A N i).toSet := by
    intro i
    induction i with
    -- the innermost bracket `I + M / N`
    | zero =>
      intro hi
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      have h := Interval.matPlus_outer _ _
        (MatExp.mem_invNatSmul N A (hpos N (by omega) le_rfl) hM) h1
      have hf : ((N - 0 - 1).factorial : ℝ) / ((N - 0 - 1 + 1).factorial : ℝ) = (N : ℝ)⁻¹ := by
        rw [Nat.sub_zero, show N - 1 + 1 = N by omega, ← Nat.mul_factorial_pred hN,
          Nat.cast_mul, div_mul_cancel_right₀]
        exact_mod_cast (Nat.factorial_pos _).ne'
      rw [Finset.sum_range_succ, Finset.sum_range_one, hf, Nat.add_zero, pow_zero, pow_one,
        div_self (by exact_mod_cast (Nat.factorial_pos _).ne'), one_smul, add_comm]
      exact h
    -- `M` times the brackets inside, over `N - i - 1`, plus `I`
    | succ i ih =>
      intro hi
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      have hmul := Interval.matMul_outer _ _ hM (ih (by omega))
      rw [← Interval.materialiseMat_eq (Interval.matMul A (MatExp.step_horner A N i))] at hmul
      have h := Interval.matPlus_outer _ _
        (MatExp.mem_invNatSmul (N - (i + 1)) _ (hpos _ (by omega) (by omega)) hmul) h1
      -- one more bracket raises every power by one
      set m := N - (i + 1) - 1 with hm
      have e1 : N - i - 1 = m + 1 := by omega
      have e2 : N - (i + 1) = m + 1 := by omega
      have hfac : ∀ k, (((m + 1 : ℕ) : ℝ))⁻¹ * (((m + 1).factorial : ℝ)
          / ((m + 1 + k).factorial : ℝ)) = (m.factorial : ℝ) / ((m + (k + 1)).factorial : ℝ) := by
        intro k
        rw [show m + (k + 1) = m + 1 + k by omega, Nat.factorial_succ m, Nat.cast_mul]
        have h0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      -- the sum of the next bracket
      have e : (∑ k ∈ Finset.range (i + 1 + 2),
            ((m.factorial : ℝ) / ((m + k).factorial : ℝ)) • M ^ k)
          = (((N - (i + 1) : ℕ) : ℝ))⁻¹ • (M * ∑ k ∈ Finset.range (i + 2),
              (((N - i - 1).factorial : ℝ) / ((N - i - 1 + k).factorial : ℝ)) • M ^ k) + 1 := by
        rw [Finset.sum_range_succ' _ (i + 2), e1, e2, Finset.mul_sum, Finset.smul_sum]
        refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) ?_
        · rw [Matrix.mul_smul, smul_smul, hfac, ← pow_succ']
        · have h0 : ((m.factorial : ℝ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
          rw [show m + 0 = m from rfl, pow_zero, div_self h0, one_smul]
      rw [e]
      exact h
  -- all brackets are the Taylor sum
  have h := hb (N - 1) (by omega)
  have hsum : (∑ k ∈ Finset.range (N - 1 + 2),
      (((N - (N - 1) - 1).factorial : ℝ) / ((N - (N - 1) - 1 + k).factorial : ℝ)) • M ^ k)
        = Real.MatExp.expTaylor M N := by
    rw [show N - (N - 1) - 1 = 0 by omega, show N - 1 + 2 = N + 1 by omega, Real.MatExp.expTaylor]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_div]
  rw [hsum] at h
  have htail : exp M - Real.MatExp.expTaylor M N ∈ (⟨fun _ _ => neg r, fun _ _ => r⟩ :
      Interval (Mat 𝕋 n n)).toSet := by
    refine Interval.mem_mat_iff.mpr fun i j => ?_
    have h := abs_le.mp (MatExp.abs_exp_sub_expTaylor_le_expSeriesRemainder A N r hr M hM i j)
    exact ⟨by rw [toReal_neg]; exact h.1, h.2⟩
  have hfin := Interval.matPlus_outer _ _ h htail
  rwa [add_sub_cancel] at hfin

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalTaylorSeriesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalInvNatFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSeriesRemainderFloatBound
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# CORA.cpp's interval Taylor series encloses the exponential

The term of order `k` of a matrix of the box lies in the box term, the sum in the box sum, and the
tail in the remainder box.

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

theorem MatExp.expIntervalTaylorSeries_outer (A : Interval (Mat 𝕋 n n)) (N : ℕ) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalTaylorSeries A N, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.toSet := by -- --- PROOF ---
  intro E hE M hM
  unfold MatExp.expIntervalTaylorSeries at hE
  split_ifs at hE with hc
  · exact absurd hE (by simp)
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hE
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_range] at hc
  -- the terms and their sum, order by order
  have hs : ∀ k ≤ N, (∑ i ∈ Finset.range k, ((Nat.factorial i : ℝ)⁻¹) • M ^ i)
        ∈ (MatExp.step_taylor A k).1.toSet
      ∧ ((Nat.factorial k : ℝ)⁻¹) • M ^ k ∈ (MatExp.step_taylor A k).2.toSet := by
    intro k
    induction k with
    | zero =>
      intro _
      constructor
      · have h0 : (0 : Mat ℝ n n) = toRealMat (fun _ _ => (zero : 𝕋)) := by
          funext i j
          simp [toRealMat, toReal_zero]
        rw [Finset.sum_range_zero, h0]
        exact Interval.mem_point _
      · have h1 : (1 : Mat ℝ n n) = toRealMat (diagonalBlock fun _ => (one : 𝕋)) := by
          funext i j
          simp [toRealMat, diagonalBlock, Matrix.one_apply, apply_ite toReal, toReal_one,
            toReal_zero]
        rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, h1]
        exact Interval.mem_point _
    -- one order more: the sum takes the term, the term takes a factor
    | succ k ih =>
      intro hk
      obtain ⟨hsum, hterm⟩ := ih (Nat.le_of_succ_le hk)
      have hpos : 0 < toReal (nsmulDown (k + 1) (one : 𝕋)) := by
        have h := SoundFloatArithmetic.toReal_lt_of_ltStrict (hc k hk)
        rwa [toReal_zero] at h
      constructor
      · rw [Finset.sum_range_succ]
        change _ ∈ (Interval.materialiseMat _).toSet
        rw [Interval.materialiseMat_eq]
        exact Interval.matPlus_outer _ _ hsum hterm
      -- the next term: the last one times `M`, over the order
      · have hnext : ((Nat.factorial k : ℝ)⁻¹) • M ^ (k + 1) ∈ (if k = 0 then A
            else (Interval.matMul (MatExp.step_taylor A k).2 A).materialiseMat).toSet := by
          split_ifs with h0
          · subst h0
            simpa using hM
          · rw [Interval.materialiseMat_eq, pow_succ, ← Matrix.smul_mul]
            exact Interval.matMul_outer _ _ hterm hM
        -- divided by the new order
        have h := MatExp.mem_invNatSmul (k + 1) _ hpos hnext
        have e : (((k + 1 : ℕ) : ℝ))⁻¹ • ((Nat.factorial k : ℝ)⁻¹) • M ^ (k + 1)
            = ((Nat.factorial (k + 1) : ℝ)⁻¹) • M ^ (k + 1) := by
          rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
        rw [e] at h
        change _ ∈ (Interval.materialiseMat _).toSet
        rw [Interval.materialiseMat_eq]
        exact h
  -- the whole sum, then the remainder box
  obtain ⟨hsum, hterm⟩ := hs N le_rfl
  have htail : exp M - Real.MatExp.expTaylor M N ∈ (⟨fun _ _ => neg r, fun _ _ => r⟩ :
      Interval (Mat 𝕋 n n)).toSet := by
    refine Interval.mem_mat_iff.mpr fun i j => ?_
    have h := abs_le.mp (MatExp.abs_exp_sub_expTaylor_le_expSeriesRemainder A N r hr M hM i j)
    exact ⟨by rw [toReal_neg]; exact h.1, h.2⟩
  have h := Interval.matPlus_outer _ _ (Interval.matPlus_outer _ _ hsum hterm) htail
  have e : (∑ i ∈ Finset.range N, ((Nat.factorial i : ℝ)⁻¹) • M ^ i)
      + ((Nat.factorial N : ℝ)⁻¹) • M ^ N = Real.MatExp.expTaylor M N := by
    rw [Real.MatExp.expTaylor, Finset.sum_range_succ]
  rwa [e, add_sub_cancel] at h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

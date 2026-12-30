module

public import CORALean.ContSet.ProbZonotope.Float.Operations.CheckMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A density that passes the check is the largest density

## Inputs
* `tol` – relative tolerance
* `m` – the confidence bound
* `v` – the claimed density
* `S` – the covariance

## Hypotheses
* `h` – the check passes

## Conclusion
* the determinant of the symmetric part is positive and `v² (2π)ⁿ det exp(m²)` is within `tol`
  of `1`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ProbZonotope.checkMax_sound {tol m v : ℚ} {S : Matrix (Fin n) (Fin n) ℚ}
    (h : ProbZonotope.checkMax tol m S v = true) : -- --- CONCL ---
    let det := (Matrix.of fun i j => (S i j + S j i) / 2).det
    0 < det ∧ 0 ≤ v ∧
      1 - (tol : ℝ) ≤ (v : ℝ) ^ 2 * (2 * Real.pi) ^ n * (det : ℝ) * Real.exp ((m : ℝ) ^ 2) ∧
      (v : ℝ) ^ 2 * (2 * Real.pi) ^ n * (det : ℝ) * Real.exp ((m : ℝ) ^ 2) ≤
        1 + (tol : ℝ) := by -- --- PROOF ---
  intro det
  simp only [ProbZonotope.checkMax, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hdet, hv⟩, -⟩, hlo⟩, hhi⟩ := h
  set K : ℕ := max 1 ⌈m ^ 2⌉.toNat with hK
  set y : ℚ := m ^ 2 / K with hy
  -- the argument of the series is in `[0, 1]`
  have hK0 : (0 : ℚ) < K := by
    have : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact_mod_cast this
  have hmK : m ^ 2 ≤ (K : ℚ) := by
    have h0 : 0 ≤ ⌈m ^ 2⌉ := Int.ceil_nonneg (sq_nonneg _)
    have h1 : ⌈m ^ 2⌉.toNat ≤ K := le_max_right _ _
    refine (Int.le_ceil _).trans ?_
    have : ⌈m ^ 2⌉ ≤ (K : ℤ) := by omega
    exact_mod_cast this
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := by
    have : 0 ≤ y := div_nonneg (sq_nonneg _) hK0.le
    exact_mod_cast this
  have hy1 : (y : ℝ) ≤ 1 := by
    have : y ≤ 1 := (div_le_one hK0).mpr hmK
    exact_mod_cast this
  -- `exp (m²)` is the power of the exponential at the small argument
  have hexp : Real.exp ((m : ℝ) ^ 2) = Real.exp (y : ℝ) ^ K := by
    rw [← Real.exp_nat_mul]
    congr 1
    have : (K : ℚ) * y = m ^ 2 := mul_div_cancel₀ _ hK0.ne'
    exact_mod_cast this.symm
  have hsum : ((ProbZonotope.step_expSum y : ℚ) : ℝ) =
      ∑ k ∈ Finset.range 18, (y : ℝ) ^ k / (k.factorial : ℝ) := by
    simp [ProbZonotope.step_expSum]
  have low : ((ProbZonotope.step_expSum y : ℚ) : ℝ) ≤ Real.exp (y : ℝ) :=
    hsum ▸ Real.sum_le_exp_of_nonneg hy0 18
  have low0 : (0 : ℝ) ≤ ((ProbZonotope.step_expSum y : ℚ) : ℝ) := by
    rw [hsum]
    positivity
  -- the upper bound of the series
  have up : Real.exp (y : ℝ) ≤ ((ProbZonotope.step_expSum y +
      y ^ 18 * 19 / ((Nat.factorial 18 : ℚ) * 18) : ℚ) : ℝ) := by
    refine (Real.exp_bound' hy0 hy1 (n := 18) (by norm_num)).trans_eq ?_
    rw [Rat.cast_add, hsum]
    push_cast
    norm_num
  -- `π` between its two decimals
  have pl : (314159265358979323846 / 10 ^ 20 : ℝ) ≤ Real.pi :=
    le_of_lt (lt_of_le_of_lt (le_of_eq (by norm_num)) Real.pi_gt_d20)
  have pu : Real.pi ≤ (314159265358979323847 / 10 ^ 20 : ℝ) :=
    le_of_lt (lt_of_lt_of_le Real.pi_lt_d20 (le_of_eq (by norm_num)))
  -- the two bounds of the check, over the reals
  have hdr : (0 : ℝ) ≤ (det : ℝ) := by exact_mod_cast hdet.le
  have l1 := (Rat.cast_le (K := ℝ)).mpr hlo
  have u1 := (Rat.cast_le (K := ℝ)).mpr hhi
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_div, Rat.cast_natCast] at l1 u1
  refine ⟨hdet, hv, ?_, ?_⟩
  · refine l1.trans ?_
    rw [hexp]
    gcongr
  · refine le_trans ?_ u1
    rw [hexp]
    have up' := up
    simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_natCast] at up'
    gcongr

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

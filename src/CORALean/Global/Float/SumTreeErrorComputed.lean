module

public import CORALean.Global.Float.SumTreeError
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-!
# The error of a sum from the computed magnitudes

The bound of `SumTree.abs_computed_sub_le` with the sum of the magnitudes itself computed, in any
order: `n (u m + 2 η) / (1 - 2 n u)`.

## Inputs
* `ι` – names of the terms
* `u` – relative error of an operation
* `η` – absolute error of an operation
* `x` – exact terms
* `t` – order of the sum
* `s` – order of the magnitudes
* `v` – computed sum
* `m` – computed magnitudes

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hp` – both orders have the same terms
* `h` – the sum is computed in its order
* `hm` – the magnitudes are computed in theirs
* `hn` – at most `1 / (2 u)` terms

## Conclusion
* bound of the error
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem aux_combine {w S K P m E : ℝ} (hw : 0 ≤ w) (hw2 : 2 * w < 1) (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hP : P * (1 - w) ≤ 1) (hE : E ≤ (P - 1) * S + K * P)
    (g : (2 - P) * S ≤ m + K * P) : -- --- CONCL ---
    E ≤ (w * m + K) / (1 - 2 * w) := by -- --- PROOF ---
  have hw1 : 0 < 1 - w := by linarith
  have hd : 0 < 1 - 2 * w := by linarith
  have h5 : K * (P * (1 - w)) ≤ K * 1 := mul_le_mul_of_nonneg_left hP hK
  rw [le_div_iff₀ hd]
  -- the exact magnitudes, multiplied by `1 - w`
  have r1 : (1 - 2 * w) * S ≤ (1 - w) * m + K := by
    have h2 : (1 - 2 * w) ≤ (2 - P) * (1 - w) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hS
    have h4 := mul_le_mul_of_nonneg_left g hw1.le
    linarith
  -- the error, multiplied by `1 - w`
  have r4 : E * (1 - w) ≤ w * S + K := by
    have h2 : (P - 1) * (1 - w) ≤ w := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hS
    have h4 := mul_le_mul_of_nonneg_right hE hw1.le
    linarith
  refine le_of_mul_le_mul_right ?_ hw1
  have h6 := mul_le_mul_of_nonneg_right r4 hd.le
  have h7 := mul_le_mul_of_nonneg_left r1 hw
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SumTree.abs_computed_sub_le_of_magnitude {ι : Type} {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    {x : ι → ℝ} {t s : SumTree ι} (hp : s.leaves.Perm t.leaves) {v m : ℝ}
    (h : t.IsComputed u η x v) (hm : s.IsComputed u η (fun i => |x i|) m)
    (hn : 2 * t.leaves.length * u < 1) : -- --- CONCL ---
    |v - (t.leaves.map x).sum| ≤
      t.leaves.length * (u * m + 2 * η) / (1 - 2 * t.leaves.length * u) := by -- --- PROOF ---
  have e := SumTree.abs_computed_sub_le hu hη h
  have f := SumTree.abs_computed_sub_le hu hη hm
  simp only [abs_abs, hp.length_eq] at f
  rw [(hp.map fun i => |x i|).sum_eq] at f
  have hS : 0 ≤ (t.leaves.map fun i => |x i|).sum := List.sum_nonneg (by simp)
  set S := (t.leaves.map fun i => |x i|).sum
  set n := t.leaves.length
  set P := (1 + u) ^ n
  have hn0 : (0 : ℝ) ≤ n * u := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast t.one_le_length_leaves
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have hP : P * (1 - n * u) ≤ 1 := by
    -- Bernoulli's inequality
    have b1 : (1 - n * u) ≤ (1 - u) ^ n := by
      simpa [sub_eq_add_neg, mul_comm] using one_add_mul_le_pow (a := -u) (by nlinarith) n
    calc P * (1 - n * u) ≤ P * (1 - u) ^ n := mul_le_mul_of_nonneg_left b1 (by linarith)
      _ = (1 - u ^ 2) ^ n := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hK : 0 ≤ 2 * (n : ℝ) * η := by positivity
  have hKP : (2 * (n:ℝ) - 1) * η * P ≤ 2 * n * η * P := by
    have : 0 ≤ η * P := mul_nonneg hη (by linarith)
    nlinarith
  -- the exact magnitudes from the computed ones
  have g : (2 - P) * S ≤ m + 2 * n * η * P := by
    have := (abs_le.1 f).1
    nlinarith
  rw [show 2 * (n : ℝ) * u = 2 * (n * u) by ring,
    show (n : ℝ) * (u * m + 2 * η) = n * u * m + 2 * n * η by ring]
  exact aux_combine hn0 (by linarith) hS hK hP (e.trans (by linarith)) g

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

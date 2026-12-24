module

public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# `post` with `wrapping_free` does not propagate the rest of the constant part

The wrapping-free `post` of CORA and CORA.cpp maps the homogeneous set by `e = e^{AΔt}`, shifts it
by the center `c` of the constant part and adds the box of the rest, `[-w, w]`, once per step; the
rest of an earlier step is not mapped by `e`. For `x' = x + 1`, `x(0) = 0`, `Δt = 1/8` and `2`
Taylor terms the center is the series `c = Δt + Δt²/2 + Δt³/6`, the rest `w = Δt (e^{Δt} - 1 - Δt -
Δt²/2)`. After `27` steps the upper end of the set, the first step mapped `26` times, `26` centers
and `26` boxes, is below the state `e^{27/8} - 1`. `LinearSys.postNear` maps the rest for the next
step.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* state after `27` steps above the upper end of the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `e^{1/8}` to seven digits. -/
private theorem aux_exp_eighth : -- --- CONCL ---
    (11331484 : ℝ)/10^7 ≤ Real.exp (1/8) ∧ Real.exp (1/8) ≤ 11331485/10^7 := by -- --- PROOF ---
  have h := Real.exp_bound' (x := (1/8 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  have h2 := Real.sum_le_exp_of_nonneg (x := (1/8 : ℝ)) (by norm_num) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h h2
  constructor
  · refine le_trans ?_ h2; norm_num
  · refine h.trans ?_; norm_num


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.wrappingFree_misses_flow : -- --- CONCL ---
    ((1 / 8 + 1 / 128 + 1 / 3072) + 1 / 8 * (Real.exp (1 / 8) - (1 + 1 / 8 + 1 / 128)))
          * Real.exp (1 / 8) ^ 26
        + ∑ j ∈ Finset.range 26, (1 / 8 + 1 / 128 + 1 / 3072) * Real.exp (1 / 8) ^ j
        + 26 * (1 / 8 * (Real.exp (1 / 8) - (1 + 1 / 8 + 1 / 128)))
      < Real.exp (27 / 8) - 1 := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := aux_exp_eighth
  have e27 : Real.exp (27 / 8) = Real.exp (1 / 8) ^ 27 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e27]
  set e := Real.exp (1 / 8)
  have e1 : (0 : ℝ) < e - 1 := by linarith
  -- the sum of the powers
  have hs : (∑ j ∈ Finset.range 26, (1 / 8 + 1 / 128 + 1 / 3072 : ℝ) * e ^ j) * (e - 1)
      = (1 / 8 + 1 / 128 + 1 / 3072) * (e ^ 26 - 1) := by
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul]
  have p1 : (11331484 / 10 ^ 7 : ℝ) ^ 26 ≤ e ^ 26 := pow_le_pow_left₀ (by norm_num) h1 26
  have p2 : e ^ 26 ≤ (11331485 / 10 ^ 7 : ℝ) ^ 26 := pow_le_pow_left₀ (by linarith) h2 26
  rw [← sub_pos, ← mul_pos_iff_of_pos_right e1]
  have : (e ^ 27 - 1 - (((1 / 8 + 1 / 128 + 1 / 3072) + 1 / 8 * (e - (1 + 1 / 8 + 1 / 128))) *
      e ^ 26
        + ∑ j ∈ Finset.range 26, (1 / 8 + 1 / 128 + 1 / 3072) * e ^ j
        + 26 * (1 / 8 * (e - (1 + 1 / 8 + 1 / 128))))) * (e - 1)
      = (e ^ 26 * e - 1) * (e - 1) - ((1 / 8 + 1 / 128 + 1 / 3072)
        + 1 / 8 * (e - (1 + 1 / 8 + 1 / 128))) * e ^ 26 * (e - 1)
        - (1 / 8 + 1 / 128 + 1 / 3072) * (e ^ 26 - 1)
        - 26 * (1 / 8 * (e - (1 + 1 / 8 + 1 / 128))) * (e - 1) := by
    rw [← hs]; ring
  rw [this]
  -- the factor of `e^26` and the rest, bounded at the ends of the interval of `e`
  have hq : (61 / 10 ^ 7 : ℝ) - 3 / 10 ^ 7 ≤ e * (e - 1) - ((1 / 8 + 1 / 128 + 1 / 3072)
      + 1 / 8 * (e - (1 + 1 / 8 + 1 / 128))) * (e - 1) - (1 / 8 + 1 / 128 + 1 / 3072) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  have hP := mul_le_mul p1 hq (by norm_num) (by positivity)
  have hr : 0 ≤ (e - 11331484 / 10 ^ 7) * (11331485 / 10 ^ 7 - e) :=
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  norm_num at hP
  nlinarith

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

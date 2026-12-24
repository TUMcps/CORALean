module

public import CORALean.Global.Float.FormatUnits
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The residual of a rounded quotient can vanish

CORA.cpp's `div_down` returned the rounded quotient `q` of `a` and `b` unless the fused
multiply-add `q b - a` was positive. For the dividend `a = 3 · 2⁻¹⁰⁷⁴` and the divisor
`b = 1 + 2⁻⁵²` the nearest double to `a / b` is `q = a`, above the quotient, and
`q b - a = 3 · 2⁻¹¹²⁶` rounds to `0`: the result is no lower bound. `divDownNear` goes one double
down for every dividend below `2⁻⁹⁰⁰`.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the quotient rounds to `a`, the residual to `0`, and the quotient is below `a`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A count of the least unit within a half of `x` is nearest to it. -/
private theorem aux_isNearest {x : ℚ} {k : ℤ} (hk : |k| ≤ 2 ^ 53)
    (h : |k - x / 2 ^ (-1074 : ℤ)| ≤ 1 / 2) : -- --- CONCL ---
    IsNearest 53 (-1074) x (k * 2 ^ (-1074 : ℤ)) := by -- --- PROOF ---
  have hu := two_zpow_pos (-1074)
  refine ⟨⟨k, -1074, le_rfl, hk, rfl⟩, fun y hy => ?_⟩
  obtain ⟨l, rfl⟩ := hy.isUnitMultiple
  generalize (2 : ℚ) ^ (-1074 : ℤ) = u at *
  -- the distances, counted in units
  have e : ∀ j : ℤ, |(j : ℚ) * u - x| = |j - x / u| * u := fun j => by
    rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, sub_mul, div_mul_cancel₀ _ hu.ne']
  rw [e, e]
  refine mul_le_mul_of_nonneg_right ?_ hu.le
  rcases eq_or_ne l k with rfl | hl
  · exact le_rfl
  · have h1 : (1 : ℚ) ≤ |(l : ℚ) - k| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hl)
    have h2 := abs_sub_le (l : ℚ) (x / u) k
    rw [abs_sub_comm (x / u)] at h2
    linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem divDown_residual_counterexample : -- --- CONCL ---
    let a : ℚ := 3 * 2 ^ (-1074 : ℤ)
    let b : ℚ := 1 + 2 ^ (-52 : ℤ)
    IsNearest 53 (-1074) (a / b) a ∧ IsNearest 53 (-1074) (a * b - a) 0 ∧
      a / b < a := by -- --- PROOF ---
  intro a b
  have hu := two_zpow_pos (-1074)
  have hb : b = 4503599627370497 / 4503599627370496 := by norm_num [b]
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · refine aux_isNearest (k := 3) (by norm_num) ?_
    rw [show a / b / 2 ^ (-1074 : ℤ) = 3 / b by simp only [a]; field_simp, hb]
    norm_num
  · rw [show (0 : ℚ) = ((0 : ℤ) : ℚ) * 2 ^ (-1074 : ℤ) by rw [Int.cast_zero, zero_mul]]
    refine aux_isNearest (k := 0) (by norm_num) ?_
    rw [show (a * b - a) / 2 ^ (-1074 : ℤ) = 3 * (b - 1) by simp only [a]; field_simp, hb]
    norm_num
  · rw [hb, div_lt_iff₀ (by norm_num)]
    have : 0 < a := by positivity
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

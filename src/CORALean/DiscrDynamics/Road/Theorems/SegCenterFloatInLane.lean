module

public import CORALean.DiscrDynamics.Road.Operations.SegCenterFloat
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The center of a segment lies in the lane

At `ℝ` the point of `Road.segCenterFloat` lies at right angles to the mean heading from the middle
of the chord, at most half the width of the lane away.

## Inputs
* `width` – width of the lane
* `count` – number of deviation segments
* `d` – deviation segment
* `p₀` – start of the chord
* `p₁` – end of the chord
* `a₀` – heading at the start
* `a₁` – heading at the end

## Hypotheses
* `width_nonneg` – the width is not negative
* `d_nonneg` – the deviation segment is not negative
* `d_lt` – the deviation segment exists

## Conclusion
* the center lies across the chord middle, inside the lane
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem Road.segCenterFloat_in_lane (width count d : ℝ) (p₀ p₁ : ℝ × ℝ) (a₀ a₁ : ℝ)
    (width_nonneg : 0 ≤ width) (d_nonneg : 0 ≤ d) (d_lt : d + 1 ≤ count) : -- --- CONCL ---
    let q := Road.segCenterFloat Real.cos Real.sin Real.pi width count d p₀ p₁ a₀ a₁
    let m : ℝ × ℝ := (p₀.1 + (p₁.1 - p₀.1) / 2, p₀.2 + (p₁.2 - p₀.2) / 2)
    let mean := a₀ + (a₁ - a₀) / 2
    (q.1 - m.1) * Real.cos mean + (q.2 - m.2) * Real.sin mean = 0 ∧
      (q.1 - m.1) ^ 2 + (q.2 - m.2) ^ 2 ≤ (width / 2) ^ 2 := by -- --- PROOF ---
  intro q m mean
  -- the offset from the middle, at the reals
  set o := d + 1 / 2 - count / 2 with ho
  have h1 : q.1 = m.1 + o * (Real.cos (mean - Real.pi / 2) * (width / count)) := by
    change p₀.1 + (1 / 2 : ℝ) * (p₁.1 + -p₀.1) + (d + 1 / 2 + -(1 / 2 * count)) *
      (Real.cos (a₀ + 1 / 2 * (a₁ + -a₀) + -(1 / 2 * Real.pi)) * (width / count)) = _
    rw [show a₀ + 1 / 2 * (a₁ + -a₀) + -(1 / 2 * Real.pi) = mean - Real.pi / 2 by
      simp only [mean]; ring]
    simp only [m, ho]; ring
  have h2 : q.2 = m.2 + o * (Real.sin (mean - Real.pi / 2) * (width / count)) := by
    change p₀.2 + (1 / 2 : ℝ) * (p₁.2 + -p₀.2) + (d + 1 / 2 + -(1 / 2 * count)) *
      (Real.sin (a₀ + 1 / 2 * (a₁ + -a₀) + -(1 / 2 * Real.pi)) * (width / count)) = _
    rw [show a₀ + 1 / 2 * (a₁ + -a₀) + -(1 / 2 * Real.pi) = mean - Real.pi / 2 by
      simp only [mean]; ring]
    simp only [m, ho]; ring
  rw [h1, h2, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  refine ⟨by ring, ?_⟩
  -- at most half the width away
  have hc : 0 < count := by linarith
  have hb : |o * (width / count)| ≤ width / 2 := by
    have ho' : |o| ≤ count / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg (div_nonneg width_nonneg hc.le)]
    refine (mul_le_mul_of_nonneg_right ho' (div_nonneg width_nonneg hc.le)).trans (le_of_eq ?_)
    field_simp
  have hsq := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  refine le_trans (le_of_eq ?_) hsq
  linear_combination (o * (width / count)) ^ 2 * Real.sin_sq_add_cos_sq mean

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

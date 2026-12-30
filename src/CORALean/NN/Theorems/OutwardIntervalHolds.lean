module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed center and radius of an interval hold it

An interval `[lo, hi]` becomes a center and a radius, each the half of a sum computed to nearest.
Raised by the outward error of `|lo| + |hi|`, the radius reaches every point of the interval.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `lo` – lower end
* `hi` – upper end
* `t₁` – computed `hi + lo`
* `x` – computed center
* `t₂` – computed `hi - lo`
* `r` – computed radius before it is raised
* `M` – computed size of the ends
* `e` – computed error
* `r'` – computed raised radius
* `z` – point of the interval

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `ht₁` – `t₁` is rounded
* `hx` – `x` is the half of `t₁`, rounded
* `ht₂` – `t₂` is rounded
* `hr` – `r` is the half of `t₂`, rounded
* `hM` – `M` is rounded
* `he` – `e` is `2 (2 + 4) u M + 12 η`, up to its own rounding and a flush to zero
* `hr'` – `r'` is `r + e`, rounded
* `hz` – the point is in the interval

## Conclusion
* the point is within the raised radius of the center
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The raise from the computed sizes. -/
private theorem aux_raise {u η S M e : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hS : 0 ≤ S) (hM : |M - S| ≤ u * |S| + η)
    (he : 1023 / 1024 * (2 * (2 + 4) * u * M + 4 * 3 * η) - η ≤ e) : -- --- CONCL ---
    11 * (u * S) + 10 * η ≤ e := by -- --- PROOF ---
  rw [abs_of_nonneg hS] at hM
  have h1 := mul_le_mul_of_nonneg_right hu1 hS
  have h2 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hM).1] :
    4095 / 4096 * S - η ≤ M) hu
  have h3 := mul_le_mul_of_nonneg_right hu1 hη
  have h4 := mul_nonneg hu hS
  linarith

/-- A computed half of a computed sum. -/
private theorem aux_half {u η S v t x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hv : |v| ≤ S) (ht : |t - v| ≤ u * |v| + η)
    (hx : |x - t / 2| ≤ u * |t / 2| + η) : -- --- CONCL ---
    |x - v / 2| ≤ 3 / 2 * (u * S) + 2 * η := by -- --- PROOF ---
  have hS := (abs_nonneg v).trans hv
  have h1 := mul_le_mul_of_nonneg_left hv hu
  have h2 := mul_le_mul_of_nonneg_right hu1 hS
  have h3 : |t / 2| ≤ 3 / 4 * S + η := by
    rw [abs_div, abs_two]
    linarith [abs_sub_abs_le_abs_sub t v]
  have h4 := mul_le_mul_of_nonneg_left h3 hu
  have h5 := mul_le_mul_of_nonneg_right hu1 hη
  have h6 := abs_add_le (x - t / 2) ((t - v) / 2)
  rw [show x - t / 2 + (t - v) / 2 = x - v / 2 by ring, abs_div, abs_two] at h6
  have h7 := mul_nonneg hu hS
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardInterval_holds {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    {lo hi t₁ x t₂ r M e r' z : ℝ} (ht₁ : |t₁ - (hi + lo)| ≤ u * |hi + lo| + η)
    (hx : |x - t₁ / 2| ≤ u * |t₁ / 2| + η) (ht₂ : |t₂ - (hi - lo)| ≤ u * |hi - lo| + η)
    (hr : |r - t₂ / 2| ≤ u * |t₂ / 2| + η)
    (hM : |M - (|lo| + |hi|)| ≤ u * |(|lo| + |hi|)| + η)
    (he : 1023 / 1024 * (2 * (2 + 4) * u * M + 4 * 3 * η) - η ≤ e)
    (hr' : |r' - (r + e)| ≤ u * |r + e| + η) (hz : lo ≤ z ∧ z ≤ hi) : -- --- CONCL ---
    |z - x| ≤ r' := by -- --- PROOF ---
  have S0 : 0 ≤ |lo| + |hi| := by positivity
  have h1 := aux_raise hu hu1 hη S0 hM he
  have h2 := aux_half (S := |lo| + |hi|) hu hu1 hη ((abs_add_le hi lo).trans (add_comm _ _).le)
    ht₁ hx
  have h3 := aux_half (S := |lo| + |hi|) hu hu1 hη ((abs_sub hi lo).trans (add_comm _ _).le)
    ht₂ hr
  have q2 := abs_le.1 h2
  have q3 := abs_le.1 h3
  have uS := mul_nonneg hu S0
  -- the rounding of the raise
  have e0 : 0 ≤ e := by linarith
  have h4 : |r| ≤ |lo| + |hi| + 2 * η := by
    have a := abs_sub_abs_le_abs_sub r ((hi - lo) / 2)
    rw [abs_div, abs_two] at a
    have := mul_le_mul_of_nonneg_right hu1 S0
    linarith [abs_sub hi lo]
  have h5 := mul_le_mul_of_nonneg_left ((abs_add_le r e).trans
    (add_le_add h4 (abs_of_nonneg e0).le)) hu
  have h6 := mul_le_mul_of_nonneg_right hu1 e0
  have h7 := mul_le_mul_of_nonneg_right hu1 hη
  have q4 := abs_le.1 hr'
  exact abs_le.2 ⟨by linarith, by linarith⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

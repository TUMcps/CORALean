module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed offset of a ReLU's chord

The chord above a ReLU has the offset `max (-(σ l)) (h - σ h)` for its slope `σ`. Computed to
nearest, it is off by at most four roundings of `(1 + σ) m`, where `m` bounds the ends `l` and `h`.
The rows of a split (`outwardMultiplierRow_holds`) ask for this.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `σ` – slope of the chord
* `l` – lower bound of the input
* `h` – upper bound of the input
* `m` – size of the bounds
* `v₁` – computed `-(σ l)`
* `w` – computed `σ h`
* `v₂` – computed `h - σ h`

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hσ` – the slope is not negative
* `hl` – `m` bounds the lower bound
* `hh` – `m` bounds the upper bound
* `hv₁` – `v₁` is rounded
* `hw` – `w` is rounded
* `hv₂` – `v₂` is rounded

## Conclusion
* the exact offset is at most `(1 + σ) m`, and the computed one differs by four roundings of it
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardChordOffset_le {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    {σ l h m v₁ w v₂ : ℝ} (hσ : 0 ≤ σ) (hl : |l| ≤ m) (hh : |h| ≤ m)
    (hv₁ : |v₁ - -(σ * l)| ≤ u * |σ * l| + η) (hw : |w - σ * h| ≤ u * |σ * h| + η)
    (hv₂ : |v₂ - (h - w)| ≤ u * |h - w| + η) : -- --- CONCL ---
    |max (-(σ * l)) (h - σ * h)| ≤ (1 + σ) * m ∧
      |max v₁ v₂ - max (-(σ * l)) (h - σ * h)|
        ≤ 4 * (u * ((1 + σ) * m)) + 4 * η := by -- --- PROOF ---
  have m0 := (abs_nonneg l).trans hl
  have sm := mul_nonneg hσ m0
  have um := mul_nonneg hu m0
  have usm := mul_nonneg hu sm
  -- the products are at most `σ m`
  have b1 : |σ * l| ≤ σ * m := by
    rw [abs_mul, abs_of_nonneg hσ]; exact mul_le_mul_of_nonneg_left hl hσ
  have b2 : |σ * h| ≤ σ * m := by
    rw [abs_mul, abs_of_nonneg hσ]; exact mul_le_mul_of_nonneg_left hh hσ
  have c1 := mul_le_mul_of_nonneg_left b1 hu
  have c2 := mul_le_mul_of_nonneg_left b2 hu
  constructor
  · refine abs_max_le_max_abs_abs.trans (max_le ?_ ?_)
    · rw [abs_neg]; linarith
    · linarith [abs_sub h (σ * h)]
  · -- both ends, the larger error of the two
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) ?_)
    have d1 : |h - w| ≤ m + 2 * (σ * m) + η := by
      have a := abs_sub h w
      have a2 := abs_sub_abs_le_abs_sub w (σ * h)
      have a3 := mul_le_mul_of_nonneg_right hu1 sm
      linarith
    have d2 := mul_le_mul_of_nonneg_left d1 hu
    have d3 := mul_le_mul_of_nonneg_right hu1 hη
    have a := abs_sub (v₂ - (h - w)) (w - σ * h)
    rw [show v₂ - (h - w) - (w - σ * h) = v₂ - (h - σ * h) by ring] at a
    linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

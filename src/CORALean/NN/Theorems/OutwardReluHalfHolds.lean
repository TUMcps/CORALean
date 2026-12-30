module

public import CORALean.NN.Theorems.OutwardReluUpperLe
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Half the computed upper line of a ReLU is exact and holds it

The raised offset of the upper line (`outwardReluUpper_le`) is at least four times the least normal
number: its half is normal too, so halving it rounds nothing. For a slope in `[0, 1]`, the ReLU lies
within that half of the line's middle. The search on affine forms gives a crossing neuron this half
as the coefficient of its factor.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `a` – slope
* `l` – lower bound of the input
* `h` – upper bound of the input
* `v₁` – computed `-a l`
* `w` – computed `a h`
* `v₂` – computed `h - a h`
* `s` – computed `1 + a`
* `M` – computed sizes
* `e` – computed error
* `o` – computed raised offset
* `z` – value that goes into the ReLU

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hηu` – the absolute error is at most the relative one
* `ha0` – the slope is not negative
* `ha1` – the slope is at most 1
* `hl` – the lower bound is not positive
* `hh` – the upper bound is not negative
* `hv₁` – `v₁` is rounded
* `hw` – `w` is rounded
* `hv₂` – `v₂` is rounded
* `hs` – `s` is rounded
* `hM` – `M` is rounded
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = N = 8`, up to its own rounding and a flush to zero
* `ho` – `o` is the larger of `v₁` and `v₂`, plus `e`, rounded
* `hz` – the input lies in its bounds

## Conclusion
* the offset is at least four times the least normal number, and the ReLU is within its half of the
  line's middle
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardReluHalf_holds {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hηu : η ≤ u) {a l h : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hl : l ≤ 0) (hh : 0 ≤ h)
    {v₁ w v₂ s M e o : ℝ} (hv₁ : |v₁ - -(a * l)| ≤ u * |a * l| + η)
    (hw : |w - a * h| ≤ u * |a * h| + η) (hv₂ : |v₂ - (h - w)| ≤ u * |h - w| + η)
    (hs : |s - (a + 1)| ≤ u * |a + 1| + η)
    (hM : |M - s * max (-l) h| ≤ u * |s * max (-l) h| + η)
    (he : 1023 / 1024 * (2 * (8 + 4) * u * M + 4 * 8 * η) - η ≤ e)
    (ho : |o - (max v₁ v₂ + e)| ≤ u * |max v₁ v₂ + e| + η) {z : ℝ}
    (hz : l ≤ z ∧ z ≤ h) : -- --- CONCL ---
    4 * η ≤ o ∧ |max z 0 - (a * z + o / 2)| ≤ o / 2 := by -- --- PROOF ---
  have hup := outwardReluUpper_le hu hu1 hη hηu ha0 hl hh hv₁ hw hv₂ hs hM he ho hz
  have small : ∀ {x : ℝ}, 0 ≤ x → u * x ≤ 1 / 4096 * x := fun hx =>
    mul_le_mul_of_nonneg_right hu1 hx
  constructor
  · -- the computed sizes are at least `-η`
    have hB : 0 ≤ max (-l) h := hh.trans (le_max_right _ _)
    rw [abs_of_nonneg (by linarith : 0 ≤ a + 1)] at hs
    have hs0 : 0 ≤ s := by linarith [(abs_le.1 hs).1, small (by linarith : 0 ≤ a + 1)]
    have hsB := mul_nonneg hs0 hB
    rw [abs_of_nonneg hsB] at hM
    have hM0 : -η ≤ M := by linarith [(abs_le.1 hM).1, small hsB]
    have he0 : 30 * η ≤ e := by linarith [mul_le_mul_of_nonneg_left hM0 hu, small hη]
    -- the larger end is at least `-η`
    have hal : 0 ≤ -(a * l) := by linarith [mul_nonneg ha0 (neg_nonneg.2 hl)]
    rw [← abs_neg (a * l), abs_of_nonneg hal] at hv₁
    have hm : -η ≤ max v₁ v₂ :=
      (by linarith [(abs_le.1 hv₁).1, small hal] : -η ≤ v₁).trans (le_max_left _ _)
    have h0 : 0 ≤ max v₁ v₂ + e := by linarith
    rw [abs_of_nonneg h0] at ho
    linarith [(abs_le.1 ho).1, small h0]
  · -- the line without its offset is below the ReLU
    have hlow : a * z ≤ max z 0 := by
      rcases le_total z 0 with h0 | h0
      · exact (mul_nonpos_of_nonneg_of_nonpos ha0 h0).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left h0 ha1).trans (le_max_left _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

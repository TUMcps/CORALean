module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed upper line of a ReLU lies above it

Over `[l, h]` with `l ≤ 0 ≤ h`, a line of slope `a ≥ 0` lies above `max z 0` if its offset is at
least `-a l` and `h - a h`. The larger of the two, computed to nearest and raised by the outward
error of the sizes `(1 + a) max(-l, h)`, is such an offset. The backward pass uses this line.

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
* the ReLU is at most the line
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The ends of `max z 0 - a z` from above. -/
private theorem aux_end {a l h z : ℝ} (ha0 : 0 ≤ a) (hl : l ≤ 0)
    (hz : l ≤ z ∧ z ≤ h) : -- --- CONCL ---
    max z 0 - a * z ≤ -(a * l) ∨ max z 0 - a * z ≤ h - a * h := by -- --- PROOF ---
  have h1 := mul_nonneg ha0 (sub_nonneg.2 hz.1)
  rcases le_total z 0 with h0 | h0
  · rw [max_eq_right h0]
    exact Or.inl (by linarith)
  · rw [max_eq_left h0]
    -- a slope above 1 has its largest value at 0
    rcases le_total a 1 with h2 | h2
    · have := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hz.2)
      exact Or.inr (by linarith)
    · have := mul_nonneg (sub_nonneg.2 h2) h0
      have := mul_nonneg ha0 (neg_nonneg.2 hl)
      exact Or.inl (by linarith)

/-- The computed error pays for a few roundings at the size `(1 + a) B`. -/
private theorem aux_error {u η a B s M e : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hηu : η ≤ u) (ha0 : 0 ≤ a) (hB : 0 ≤ B) (hs : |s - (a + 1)| ≤ u * |a + 1| + η)
    (hM : |M - s * B| ≤ u * |s * B| + η)
    (he : 1023 / 1024 * (2 * (8 + 4) * u * M + 4 * 8 * η) - η ≤ e) : -- --- CONCL ---
    23 * (u * ((a + 1) * B)) + 30 * η ≤ e := by -- --- PROOF ---
  rw [abs_of_nonneg (by linarith : 0 ≤ a + 1)] at hs
  have hs1 : 4094 / 4096 * (a + 1) ≤ s := by
    have := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ a + 1)
    linarith [(abs_le.1 hs).1]
  have hsB := mul_le_mul_of_nonneg_right hs1 hB
  have h0 : 0 ≤ s * B := le_trans (by positivity) hsB
  rw [abs_of_nonneg h0] at hM
  have hM1 : 4092 / 4096 * ((a + 1) * B) - η ≤ M := by
    have := mul_le_mul_of_nonneg_right hu1 h0
    have : 0 ≤ (a + 1) * B := by positivity
    linarith [(abs_le.1 hM).1]
  have h1 := mul_le_mul_of_nonneg_left hM1 hu
  have h2 := mul_le_mul_of_nonneg_right hu1 hη
  have h3 : 0 ≤ u * ((a + 1) * B) := by positivity
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardReluUpper_le {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hηu : η ≤ u) {a l h : ℝ} (ha0 : 0 ≤ a) (hl : l ≤ 0) (hh : 0 ≤ h) {v₁ w v₂ s M e o : ℝ}
    (hv₁ : |v₁ - -(a * l)| ≤ u * |a * l| + η) (hw : |w - a * h| ≤ u * |a * h| + η)
    (hv₂ : |v₂ - (h - w)| ≤ u * |h - w| + η) (hs : |s - (a + 1)| ≤ u * |a + 1| + η)
    (hM : |M - s * max (-l) h| ≤ u * |s * max (-l) h| + η)
    (he : 1023 / 1024 * (2 * (8 + 4) * u * M + 4 * 8 * η) - η ≤ e)
    (ho : |o - (max v₁ v₂ + e)| ≤ u * |max v₁ v₂ + e| + η) {z : ℝ}
    (hz : l ≤ z ∧ z ≤ h) : -- --- CONCL ---
    max z 0 ≤ a * z + o := by -- --- PROOF ---
  set B := max (-l) h
  have hB1 : -l ≤ B := le_max_left _ _
  have hB2 : h ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hh.trans hB2
  have hE := aux_error hu hu1 hη hηu ha0 hB hs hM he
  -- the products are at most the size `P`
  have aB : 0 ≤ a * B := by positivity
  have p1 := mul_le_mul_of_nonneg_left hB1 ha0
  have p2 := mul_le_mul_of_nonneg_left hB2 ha0
  have p3 := mul_nonneg ha0 (neg_nonneg.2 hl)
  have p4 := mul_nonneg ha0 hh
  obtain ⟨P, hP⟩ : ∃ P, P = (a + 1) * B := ⟨_, rfl⟩
  rw [← hP] at hE
  have hP' : P = a * B + B := by rw [hP]; ring
  have hP0 : 0 ≤ P := by linarith
  have small : ∀ {x y : ℝ}, |x| ≤ y → u * |x| ≤ u * y := fun hx => mul_le_mul_of_nonneg_left hx hu
  have uP := mul_le_mul_of_nonneg_right hu1 hP0
  have uP0 : 0 ≤ u * P := by positivity
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  -- the two ends
  have r1 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |a * l| ≤ P)
  have r2 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |a * h| ≤ P)
  have q1 := abs_le.1 hv₁
  have q2 := abs_le.1 hw
  have r3 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |h - w| ≤ 2 * P + η)
  have q3 := abs_le.1 hv₂
  have m1 : v₁ ≤ max v₁ v₂ := le_max_left _ _
  have m2 : v₂ ≤ max v₁ v₂ := le_max_right _ _
  have m3 : max v₁ v₂ ≤ 3 * P + 4 * η := max_le (by linarith) (by linarith)
  -- the raised offset
  have e0 : 0 ≤ e := by linarith
  have r5 : u * |max v₁ v₂ + e| ≤ u * (3 * P + 4 * η) + 1 / 4096 * e := by
    have h1 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |max v₁ v₂ + e| ≤ 3 * P + 4 * η + e)
    have h2 := mul_le_mul_of_nonneg_right hu1 e0
    linarith
  have q5 := abs_le.1 ho
  rcases aux_end ha0 hl hz with h1 | h1 <;> linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

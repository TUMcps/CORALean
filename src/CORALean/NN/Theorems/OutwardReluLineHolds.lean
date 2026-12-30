module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed line of a ReLU holds it

Over `[l, h]` with `l ≤ 0 ≤ h`, `max z 0 - a z` lies between 0 and the larger of `-a l` and
`(1 - a) h`, for any slope `a` in `[0, 1]`. Half of it, computed to nearest, is the offset of the
line and its radius; raised by the outward error of the sizes `(1 + a) max(-l, h)`, the radius holds
the ReLU around the line.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `a` – slope
* `l` – lower bound of the input
* `h` – upper bound of the input
* `v₁` – computed `-a l`
* `w` – computed `a h`
* `v₂` – computed `h - a h`
* `g` – computed half of the larger end, the offset
* `s` – computed `1 + a`
* `M` – computed sizes
* `e` – computed error
* `ρ` – computed raised radius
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
* `hg` – `g` is rounded
* `hs` – `s` is rounded
* `hM` – `M` is rounded
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = N = 8`, up to its own rounding and a flush to zero
* `hρ` – `ρ` is `g + e`, rounded
* `hz` – the input lies in its bounds

## Conclusion
* the ReLU is within the radius of the line
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The ends of `max z 0 - a z`. -/
private theorem aux_ends {a l h z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz : l ≤ z ∧ z ≤ h) : -- --- CONCL ---
    0 ≤ max z 0 - a * z ∧
      (max z 0 - a * z ≤ -(a * l) ∨ max z 0 - a * z ≤ h - a * h) := by -- --- PROOF ---
  have h1 := mul_nonneg ha0 (sub_nonneg.2 hz.1)
  have h2 := mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hz.2)
  rcases le_total z 0 with h0 | h0
  · rw [max_eq_right h0]
    have := mul_nonneg ha0 (neg_nonneg.2 h0)
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · rw [max_eq_left h0]
    have := mul_nonneg (sub_nonneg.2 ha1) h0
    exact ⟨by linarith, Or.inr (by linarith)⟩

/-- The computed error pays for a few roundings at the size `B` of the bounds. -/
private theorem aux_error {u η a B s M e : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hηu : η ≤ u) (ha0 : 0 ≤ a) (hB : 0 ≤ B) (hs : |s - (a + 1)| ≤ u * |a + 1| + η)
    (hM : |M - s * B| ≤ u * |s * B| + η)
    (he : 1023 / 1024 * (2 * (8 + 4) * u * M + 4 * 8 * η) - η ≤ e) : -- --- CONCL ---
    23 * (u * B) + 30 * η ≤ e := by -- --- PROOF ---
  -- the factor is hardly below 1
  rw [abs_of_nonneg (by linarith : 0 ≤ a + 1)] at hs
  have hs1 : 4095 / 4096 * (a + 1) - 1 / 4096 ≤ s := by
    have := mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ a + 1)
    linarith [(abs_le.1 hs).1]
  have hs2 : 4094 / 4096 ≤ s := by linarith
  have hsB := mul_le_mul_of_nonneg_right hs2 hB
  have h0 : 0 ≤ s * B := by positivity
  rw [abs_of_nonneg h0] at hM
  have hM1 : 4092 / 4096 * B - η ≤ M := by
    have := mul_le_mul_of_nonneg_right hu1 h0
    linarith [(abs_le.1 hM).1]
  have h1 := mul_le_mul_of_nonneg_left hM1 hu
  have h2 : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have h3 : 0 ≤ u * B := by positivity
  linarith

/-- The computed offset is half of the larger end, up to a few roundings. -/
private theorem aux_offset {u η a l h B v₁ w v₂ g : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hl : l ≤ 0) (hh : 0 ≤ h) (hB1 : -l ≤ B)
    (hB2 : h ≤ B) (hv₁ : |v₁ - -(a * l)| ≤ u * |a * l| + η) (hw : |w - a * h| ≤ u * |a * h| + η)
    (hv₂ : |v₂ - (h - w)| ≤ u * |h - w| + η)
    (hg : |g - max v₁ v₂ / 2| ≤ u * |max v₁ v₂ / 2| + η) : -- --- CONCL ---
    |g| ≤ 3 * B + 4 * η ∧ -(a * l) ≤ 2 * g + 8 * (u * B) + 8 * η
      ∧ h - a * h ≤ 2 * g + 8 * (u * B) + 8 * η := by -- --- PROOF ---
  have hB : 0 ≤ B := hh.trans hB2
  have huB : 0 ≤ u * B := by positivity
  have small : ∀ {x y : ℝ}, |x| ≤ y → u * |x| ≤ u * y := fun hx => mul_le_mul_of_nonneg_left hx hu
  -- the products are at most the size of the bounds
  have p1 : 0 ≤ -(a * l) ∧ -(a * l) ≤ B :=
    ⟨by nlinarith, by nlinarith⟩
  have p2 : 0 ≤ a * h ∧ a * h ≤ B := ⟨by positivity, by nlinarith⟩
  have r1 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |a * l| ≤ B)
  have r2 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |a * h| ≤ B)
  have q1 := abs_le.1 hv₁
  have q2 := abs_le.1 hw
  have uB : u * B ≤ 1 / 4096 * B := mul_le_mul_of_nonneg_right hu1 hB
  have uη : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have r3 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |h - w| ≤ 2 * B + η)
  have q3 := abs_le.1 hv₂
  -- the larger end and its half
  have m1 : v₁ ≤ max v₁ v₂ := le_max_left _ _
  have m2 : v₂ ≤ max v₁ v₂ := le_max_right _ _
  have m3 : max v₁ v₂ ≤ 3 * B + 4 * η := max_le (by linarith) (by linarith)
  have r4 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |max v₁ v₂ / 2| ≤ 2 * B + 2 * η)
  have q4 := abs_le.1 hg
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardReluLine_holds {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hηu : η ≤ u) {a l h : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hl : l ≤ 0) (hh : 0 ≤ h)
    {v₁ w v₂ g s M e ρ : ℝ} (hv₁ : |v₁ - -(a * l)| ≤ u * |a * l| + η)
    (hw : |w - a * h| ≤ u * |a * h| + η) (hv₂ : |v₂ - (h - w)| ≤ u * |h - w| + η)
    (hg : |g - max v₁ v₂ / 2| ≤ u * |max v₁ v₂ / 2| + η) (hs : |s - (a + 1)| ≤ u * |a + 1| + η)
    (hM : |M - s * max (-l) h| ≤ u * |s * max (-l) h| + η)
    (he : 1023 / 1024 * (2 * (8 + 4) * u * M + 4 * 8 * η) - η ≤ e)
    (hρ : |ρ - (g + e)| ≤ u * |g + e| + η) {z : ℝ} (hz : l ≤ z ∧ z ≤ h) : -- --- CONCL ---
    |max z 0 - (a * z + g)| ≤ ρ := by -- --- PROOF ---
  set B := max (-l) h
  have hB1 : -l ≤ B := le_max_left _ _
  have hB2 : h ≤ B := le_max_right _ _
  have hB : 0 ≤ B := hh.trans hB2
  have uη : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have hE := aux_error hu hu1 hη hηu ha0 hB hs hM he
  have huB : 0 ≤ u * B := by positivity
  have small : ∀ {x y : ℝ}, |x| ≤ y → u * |x| ≤ u * y := fun hx => mul_le_mul_of_nonneg_left hx hu
  obtain ⟨g1, g2, g3⟩ := aux_offset hu hu1 hη ha0 ha1 hl hh hB1 hB2 hv₁ hw hv₂ hg
  -- the raised radius
  have e0 : 0 ≤ e := by linarith
  have r5 : u * |g + e| ≤ u * (3 * B + 4 * η) + 1 / 4096 * e := by
    have h1 := small ((abs_add_le g e).trans (add_le_add g1 (abs_of_nonneg e0).le))
    have h2 := mul_le_mul_of_nonneg_right hu1 e0
    linarith
  have q5 := abs_le.1 hρ
  -- both ends of the ReLU around the line
  have ends := aux_ends ha0 ha1 hz
  refine abs_le.2 ⟨by linarith [ends.1], ?_⟩
  rcases ends.2 with h1 | h1 <;> linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

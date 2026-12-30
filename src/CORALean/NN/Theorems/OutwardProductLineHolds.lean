module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed line of a product holds it

With `a = a₀ + x` and `b = b₀ + y`, `a b = b₀ a + a₀ b - a₀ b₀ + x y`, and for any scale `s > 0`
`4 x y = (s x + y / s)² - (s x - y / s)²`. The radii `S` and `D` of the two squares bound `x y` from
both sides; the code takes the better end of two scales. Its offset and radius are computed to
nearest; raised by the outward error of `T₁² + T₂² + |a₀ b₀|`, where `T` bounds both radii of a
scale, the radius holds the product around the line.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `r` – number of generators
* `a₀` – center of the first factor
* `b₀` – center of the second factor
* `S` – radii of the sums, for both scales
* `D` – radii of the differences
* `T` – bounds of both radii
* `S'` – computed radii of the sums
* `D'` – computed radii of the differences
* `Sq` – computed squares of `S'`
* `Dq` – computed squares of `D'`
* `H` – computed upper ends
* `L` – computed lower ends, negated
* `p` – computed sum of the better ends
* `p'` – computed half of it
* `g` – computed product of the centers
* `o` – computed offset
* `w` – computed difference of the better ends
* `w'` – computed half of it
* `M` – computed sizes
* `e` – computed error
* `ρ` – computed raised radius
* `x` – deviation of the first factor
* `y` – deviation of the second factor

## Hypotheses
* `hu` – the relative error is not negative
* `hη` – the absolute error is not negative
* `hηu` – the absolute error is far below the relative one
* `hr` – few enough generators for the formula
* `hS` – the radii of the sums are at most their bounds
* `hD` – and so are those of the differences
* `hS0` – the radii of the sums are not negative
* `hD0` – nor are those of the differences
* `hS'` – the radii of the sums are computed up to their rounding
* `hD'` – and so are those of the differences
* `hSq` – `Sq` is rounded
* `hDq` – `Dq` is rounded
* `hH` – `H` is rounded
* `hL` – `L` is rounded
* `hp` – `p` is rounded
* `hp'` – `p'` is rounded
* `hg` – `g` is rounded
* `ho` – `o` is rounded
* `hw` – `w` is rounded
* `hw'` – `w'` is rounded
* `hM` – `M` holds the sizes up to its rounding
* `he` – `e` is `2 (k + 4) u M + 4 N η` with `k = 2 r + 16` and `N = 4 r + 16`, up to its own
  rounding and a flush to zero
* `hρ` – `ρ` is `w' + e`, rounded
* `hxy` – the product of the deviations lies between the ends of either scale

## Conclusion
* the product is within the radius of the line
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The square of a computed radius. -/
private theorem aux_square {K ζ S T S' : ℝ} (hK : 0 ≤ K) (hK1 : K ≤ 1 / 2048) (hζ : 0 ≤ ζ)
    (hζK : ζ ≤ K / 128) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hS' : |S' - S| ≤ 1024 / 1023 * K * T + ζ) : -- --- CONCL ---
    |S' ^ 2 - S ^ 2| ≤ 2.03 * (K * T ^ 2) + 3 * ζ
      ∧ S' ^ 2 ≤ 1.1 * T ^ 2 + 3 * ζ := by -- --- PROOF ---
  have hT : 0 ≤ T := hS0.trans hS
  have hQ : 0 ≤ T ^ 2 := by positivity
  have hKQ : 0 ≤ K * T ^ 2 := by positivity
  -- products of small numbers
  have hKT : K * T ≤ 1 / 2048 * T := mul_le_mul_of_nonneg_right hK1 hT
  have d1 : |S' - S| ≤ T / 1000 + ζ := by linarith
  have d2 : |S' + S| ≤ 2.001 * T + ζ := by
    have := abs_le.1 d1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : |S' ^ 2 - S ^ 2| ≤ (1024 / 1023 * K * T + ζ) * (2.001 * T + ζ) := by
    rw [show S' ^ 2 - S ^ 2 = (S' - S) * (S' + S) by ring, abs_mul]
    exact mul_le_mul hS' d2 (abs_nonneg _) (by positivity)
  have h2 : ζ * T ≤ ζ / 2 + ζ * T ^ 2 / 2 := by
    have := mul_nonneg hζ (sq_nonneg (T - 1))
    linarith
  have h3 : ζ * T ^ 2 ≤ K / 128 * T ^ 2 := mul_le_mul_of_nonneg_right hζK hQ
  have h4 : ζ * ζ ≤ 1 / 128 * ζ := mul_le_mul_of_nonneg_right (by linarith) hζ
  have h5 : K * T * ζ ≤ 1 / 2048 * T * ζ := mul_le_mul_of_nonneg_right hKT hζ
  have h6 : |S' ^ 2 - S ^ 2| ≤ 2.03 * (K * T ^ 2) + 3 * ζ := by linarith
  -- the computed square
  have h7 : S ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have h8 : K * T ^ 2 ≤ 1 / 2048 * T ^ 2 := mul_le_mul_of_nonneg_right hK1 hQ
  exact ⟨h6, by linarith [(abs_le.1 h6).2]⟩

/-- A quarter of a square, computed from a number of size `B`. -/
private theorem aux_quarter {u η B s q h : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hs : s ≤ B) (hq : |q - s| ≤ u * |s| + η)
    (hh : |h - q / 4| ≤ u * |q / 4| + η) : -- --- CONCL ---
    |h - s / 4| ≤ 0.6 * (u * B) + 2 * η := by -- --- PROOF ---
  have hB : 0 ≤ B := hs0.trans hs
  rw [abs_of_nonneg hs0] at hq
  have u1 := mul_le_mul_of_nonneg_left hs hu
  have u2 : u * B ≤ 1 / 4096 * B := mul_le_mul_of_nonneg_right hu1 hB
  have u3 : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have u4 : 0 ≤ u * B := by positivity
  have q1 := abs_le.1 hq
  have q2 : |q / 4| ≤ 0.26 * B + η := abs_le.2 ⟨by linarith, by linarith⟩
  have u5 := mul_le_mul_of_nonneg_left q2 hu
  have q3 := abs_le.1 hh
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A computed end, a quarter of the computed square. -/
private theorem aux_end {u η K ζ S T S' q h : ℝ} (hu : 0 ≤ u) (huK : 6 * u ≤ K) (hη : 0 ≤ η)
    (hK1 : K ≤ 1 / 2048) (hζ : 0 ≤ ζ) (hζK : ζ ≤ K / 128) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hS' : |S' - S| ≤ 1024 / 1023 * K * T + ζ) (hq : |q - S' ^ 2| ≤ u * |S' ^ 2| + η)
    (hh : |h - q / 4| ≤ u * |q / 4| + η) : -- --- CONCL ---
    |h - S ^ 2 / 4| ≤ 0.7 * (K * T ^ 2) + ζ + 2 * η
      ∧ |h| ≤ 0.3 * T ^ 2 + 2 * ζ + 2 * η := by -- --- PROOF ---
  have hK : 0 ≤ K := by linarith
  obtain ⟨h1, h2⟩ := aux_square hK hK1 hζ hζK hS0 hS hS'
  have hu1 : u ≤ 1 / 4096 := by linarith
  have h3 := aux_quarter hu hu1 hη (by positivity) h2 hq hh
  -- the relative errors at the size of the square
  have u2 : u * T ^ 2 ≤ K / 6 * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have u3 : u * ζ ≤ 1 / 4096 * ζ := mul_le_mul_of_nonneg_right hu1 hζ
  have u5 : K * T ^ 2 ≤ 1 / 2048 * T ^ 2 := mul_le_mul_of_nonneg_right hK1 (by positivity)
  have u6 : 0 ≤ K * T ^ 2 := by positivity
  have h4 : 0 ≤ S ^ 2 ∧ S ^ 2 ≤ T ^ 2 := ⟨by positivity, pow_le_pow_left₀ hS0 hS 2⟩
  have q3 := abs_le.1 h3
  have q4 := abs_le.1 h1
  have h5 : |h - S ^ 2 / 4| ≤ 0.7 * (K * T ^ 2) + ζ + 2 * η :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have q5 := abs_le.1 h5
  exact ⟨h5, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The offset from the better ends. -/
private theorem aux_offset {u η B c h l p p' g o : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (hh : |h| ≤ B) (hl : |l| ≤ B) (hp : |p - (l + h)| ≤ u * |l + h| + η)
    (hp' : |p' - p / 2| ≤ u * |p / 2| + η) (hg : |g - c| ≤ u * |c| + η)
    (ho : |o - (p' - g)| ≤ u * |p' - g| + η) : -- --- CONCL ---
    |o - ((l + h) / 2 - c)| ≤ 4 * (u * B) + 3 * (u * |c|) + 4 * η := by -- --- PROOF ---
  have hB : 0 ≤ B := (abs_nonneg _).trans hh
  have small : ∀ {x y : ℝ}, |x| ≤ y → u * |x| ≤ u * y := fun hx => mul_le_mul_of_nonneg_left hx hu
  have v1 : u * B ≤ 1 / 4096 * B := mul_le_mul_of_nonneg_right hu1 hB
  have v2 : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have v3 : u * |c| ≤ 1 / 4096 * |c| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
  have v4 : 0 ≤ u * |c| := by positivity
  have v5 : 0 ≤ u * B := by positivity
  have a1 := abs_le.1 hh
  have a2 := abs_le.1 hl
  -- step by step
  have b1 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |l + h| ≤ 2 * B)
  have c1 := abs_le.1 hp
  have b2 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |p / 2| ≤ 1.01 * B + η)
  have c2 := abs_le.1 hp'
  have c3 := abs_le.1 hg
  have c4 := abs_le.1 (le_refl |c|)
  have b3 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |p' - g| ≤ 1.1 * B + 1.1 * |c| + 4 * η)
  have c5 := abs_le.1 ho
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The raised radius from the better ends. -/
private theorem aux_radius {u η B h l w w' e ρ : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (he : 0 ≤ e) (hh : |h| ≤ B) (hl : |l| ≤ B)
    (hw : |w - (h - l)| ≤ u * |h - l| + η) (hw' : |w' - w / 2| ≤ u * |w / 2| + η)
    (hρ : |ρ - (w' + e)| ≤ u * |w' + e| + η) : -- --- CONCL ---
    (h - l) / 2 + 4095 / 4096 * e - 4 * (u * B) - 3 * η ≤ ρ := by -- --- PROOF ---
  have hB : 0 ≤ B := (abs_nonneg _).trans hh
  have small : ∀ {x y : ℝ}, |x| ≤ y → u * |x| ≤ u * y := fun hx => mul_le_mul_of_nonneg_left hx hu
  have v1 : u * B ≤ 1 / 4096 * B := mul_le_mul_of_nonneg_right hu1 hB
  have v2 : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have v3 : u * e ≤ 1 / 4096 * e := mul_le_mul_of_nonneg_right hu1 he
  have v5 : 0 ≤ u * B := by positivity
  have a1 := abs_le.1 hh
  have a2 := abs_le.1 hl
  -- step by step
  have b1 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |h - l| ≤ 2 * B)
  have c1 := abs_le.1 hw
  have b2 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |w / 2| ≤ 1.01 * B + η)
  have c2 := abs_le.1 hw'
  have b3 := small (abs_le.2 ⟨by linarith, by linarith⟩ : |w' + e| ≤ 1.1 * B + 3 * η + e)
  have c3 := (abs_le.1 hρ).1
  linarith

/-- The computed error pays for the ends of both scales, the offset and the radius. -/
private theorem aux_error {u η r Q c M e : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hr0 : 0 ≤ r)
    (hr : (2 * r + 20) * u ≤ 1 / 1024) (hQ : 0 ≤ Q) (hc : 0 ≤ c)
    (hM : 1023 / 1024 * (Q + c) - 8 * η ≤ M)
    (he : 1023 / 1024 * (2 * (2 * r + 20) * u * M + 4 * (4 * r + 16) * η) - η
      ≤ e) : -- --- CONCL ---
    3.9 * ((r + 6) * u * Q) + 14 * (u * Q) + 38 * (u * c) + (15 * r + 60) * η
      ≤ e := by -- --- PROOF ---
  have h1 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (2 * r + 20) * u)
  have h2 := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 8 * η)
  have h3 : 0 ≤ r * u * c := by positivity
  have h4 : 0 ≤ r * u * Q := by positivity
  have h5 : 0 ≤ u * c := by positivity
  have h6 : 0 ≤ u * Q := by positivity
  have h7 : 0 ≤ r * η := by positivity
  linarith

/-- The smaller of two computed ends is of their size, and still an upper bound. -/
private theorem aux_smaller {K ζ η T₀ T₁ H₀ H₁ S₀ S₁ z : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ T₀)
    (h1 : 0 ≤ T₁)
    (e1 : |H₀ - S₀ / 4| ≤ 0.7 * (K * T₀) + ζ + 2 * η ∧ |H₀| ≤ 0.3 * T₀ + 2 * ζ + 2 * η)
    (e2 : |H₁ - S₁ / 4| ≤ 0.7 * (K * T₁) + ζ + 2 * η ∧ |H₁| ≤ 0.3 * T₁ + 2 * ζ + 2 * η)
    (z0 : z ≤ S₀ / 4) (z1 : z ≤ S₁ / 4) : -- --- CONCL ---
    |min H₀ H₁| ≤ 0.3 * (T₀ + T₁) + 2 * ζ + 2 * η
      ∧ z ≤ min H₀ H₁ + (0.7 * (K * (T₀ + T₁)) + ζ + 2 * η) := by -- --- PROOF ---
  have k0 : 0 ≤ K * T₀ := by positivity
  have k1 : 0 ≤ K * T₁ := by positivity
  have k2 : K * (T₀ + T₁) = K * T₀ + K * T₁ := by ring
  have a0 := abs_le.1 e1.2
  have a1 := abs_le.1 e2.2
  have b0 := (abs_le.1 e1.1).1
  have b1 := (abs_le.1 e2.1).1
  refine ⟨abs_le.2 ⟨le_min ?_ ?_, (min_le_left _ _).trans ?_⟩, sub_le_iff_le_add.1 (le_min ?_ ?_)⟩
  · linarith only [a0.1, h1]
  · linarith only [a1.1, h0]
  · linarith only [a0.2, h1]
  · linarith only [b0, z0, k1, k2]
  · linarith only [b1, z1, k0, k2]

/-- The better ends are of the size of both scales, and still hold the product. -/
private theorem aux_better {K ζ η T₀ T₁ H₀ H₁ L₀ L₁ S₀ S₁ D₀ D₁ z : ℝ} (hK : 0 ≤ K) (h0 : 0 ≤ T₀)
    (h1 : 0 ≤ T₁)
    (e1 : |H₀ - S₀ / 4| ≤ 0.7 * (K * T₀) + ζ + 2 * η ∧ |H₀| ≤ 0.3 * T₀ + 2 * ζ + 2 * η)
    (e2 : |H₁ - S₁ / 4| ≤ 0.7 * (K * T₁) + ζ + 2 * η ∧ |H₁| ≤ 0.3 * T₁ + 2 * ζ + 2 * η)
    (e3 : |L₀ - D₀ / 4| ≤ 0.7 * (K * T₀) + ζ + 2 * η ∧ |L₀| ≤ 0.3 * T₀ + 2 * ζ + 2 * η)
    (e4 : |L₁ - D₁ / 4| ≤ 0.7 * (K * T₁) + ζ + 2 * η ∧ |L₁| ≤ 0.3 * T₁ + 2 * ζ + 2 * η)
    (z0 : -(D₀ / 4) ≤ z ∧ z ≤ S₀ / 4) (z1 : -(D₁ / 4) ≤ z ∧ z ≤ S₁ / 4) : -- --- CONCL ---
    |min H₀ H₁| ≤ 0.3 * (T₀ + T₁) + 2 * ζ + 2 * η
      ∧ |max (-L₀) (-L₁)| ≤ 0.3 * (T₀ + T₁) + 2 * ζ + 2 * η
      ∧ z ≤ min H₀ H₁ + (0.7 * (K * (T₀ + T₁)) + ζ + 2 * η)
      ∧ max (-L₀) (-L₁) - (0.7 * (K * (T₀ + T₁)) + ζ + 2 * η) ≤ z := by -- --- PROOF ---
  obtain ⟨a1, a2⟩ := aux_smaller hK h0 h1 e1 e2 z0.2 z1.2
  obtain ⟨a3, a4⟩ := aux_smaller (z := -z) hK h0 h1 e3 e4 (neg_le.1 z0.1) (neg_le.1 z1.1)
  rw [max_neg_neg, abs_neg]
  exact ⟨a1, a3, a2, by linarith only [a4]⟩

/-- The line from the better ends. -/
private theorem aux_close {u η r K ζ Q a₀ b₀ h l p p' g o w w' M e ρ x y : ℝ} (hu : 0 ≤ u)
    (hη : 0 ≤ η) (hr : (2 * r + 20) * u ≤ 1 / 1024) (r0 : 0 ≤ r) (hQ : 0 ≤ Q)
    (hK : K = (r + 6) * u) (hz : ζ = (6 * r + 12) * η) (hh : |h| ≤ 0.3 * Q + 2 * ζ + 2 * η)
    (hl : |l| ≤ 0.3 * Q + 2 * ζ + 2 * η) (up : x * y ≤ h + (0.7 * (K * Q) + ζ + 2 * η))
    (lo : l - (0.7 * (K * Q) + ζ + 2 * η) ≤ x * y) (hp : |p - (l + h)| ≤ u * |l + h| + η)
    (hp' : |p' - p / 2| ≤ u * |p / 2| + η) (hg : |g - a₀ * b₀| ≤ u * |a₀ * b₀| + η)
    (ho : |o - (p' - g)| ≤ u * |p' - g| + η) (hw : |w - (h - l)| ≤ u * |h - l| + η)
    (hw' : |w' - w / 2| ≤ u * |w / 2| + η)
    (hM : 1023 / 1024 * (Q + |a₀ * b₀|) - 8 * η ≤ M)
    (he : 1023 / 1024 * (2 * (2 * r + 20) * u * M + 4 * (4 * r + 16) * η) - η ≤ e)
    (hρ : |ρ - (w' + e)| ≤ u * |w' + e| + η) : -- --- CONCL ---
    |(a₀ + x) * (b₀ + y) - (b₀ * (a₀ + x) + a₀ * (b₀ + y) + o)| ≤ ρ := by -- --- PROOF ---
  have hru : 0 ≤ r * u := by positivity
  have hu1 : u ≤ 1 / 4096 := by linarith
  have h1 := aux_error hu hη r0 hr hQ (abs_nonneg _) hM he
  rw [← hK] at h1
  -- nothing here is negative
  have n1 : 0 ≤ K * Q := by rw [hK]; positivity
  have n2 : 0 ≤ u * Q := by positivity
  have n3 : 0 ≤ u * |a₀ * b₀| := by positivity
  have n4 : 0 ≤ r * η := by positivity
  have e0 : 0 ≤ e := by linarith
  have h2 := abs_le.1 (aux_offset hu hu1 hη hh hl hp hp' hg ho)
  have h3 := aux_radius hu hu1 hη e0 hh hl hw hw' hρ
  have ζ0 : 0 ≤ ζ := by rw [hz]; positivity
  have n5 : u * ζ ≤ 1 / 4096 * ζ := mul_le_mul_of_nonneg_right hu1 ζ0
  have n6 : u * η ≤ 1 / 4096 * η := mul_le_mul_of_nonneg_right hu1 hη
  have hz' : ζ = 6 * (r * η) + 12 * η := by rw [hz]; ring
  rw [show (a₀ + x) * (b₀ + y) - (b₀ * (a₀ + x) + a₀ * (b₀ + y) + o)
    = x * y - ((l + h) / 2) - (o - ((l + h) / 2 - a₀ * b₀)) by ring]
  exact abs_le.2 ⟨by linarith, by linarith⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardProductLine_holds {u η : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η) (hηu : η ≤ u / 1024) {r : ℕ}
    (hr : (2 * (r : ℝ) + 20) * u ≤ 1 / 1024) {a₀ b₀ : ℝ} {S D T S' D' Sq Dq H L : Fin 2 → ℝ}
    (hS : ∀ i, S i ≤ T i) (hD : ∀ i, D i ≤ T i) (hS0 : ∀ i, 0 ≤ S i) (hD0 : ∀ i, 0 ≤ D i)
    (hS' : ∀ i, |S' i - S i| ≤ 1024 / 1023 * ((r + 6) * u) * T i + (6 * r + 12) * η)
    (hD' : ∀ i, |D' i - D i| ≤ 1024 / 1023 * ((r + 6) * u) * T i + (6 * r + 12) * η)
    (hSq : ∀ i, |Sq i - S' i ^ 2| ≤ u * |S' i ^ 2| + η)
    (hDq : ∀ i, |Dq i - D' i ^ 2| ≤ u * |D' i ^ 2| + η)
    (hH : ∀ i, |H i - Sq i / 4| ≤ u * |Sq i / 4| + η)
    (hL : ∀ i, |L i - Dq i / 4| ≤ u * |Dq i / 4| + η) {p p' g o w w' M e ρ : ℝ}
    (hp : |p - (max (-L 0) (-L 1) + min (H 0) (H 1))|
      ≤ u * |max (-L 0) (-L 1) + min (H 0) (H 1)| + η)
    (hp' : |p' - p / 2| ≤ u * |p / 2| + η) (hg : |g - a₀ * b₀| ≤ u * |a₀ * b₀| + η)
    (ho : |o - (p' - g)| ≤ u * |p' - g| + η)
    (hw : |w - (min (H 0) (H 1) - max (-L 0) (-L 1))|
      ≤ u * |min (H 0) (H 1) - max (-L 0) (-L 1)| + η)
    (hw' : |w' - w / 2| ≤ u * |w / 2| + η)
    (hM : 1023 / 1024 * (T 0 ^ 2 + T 1 ^ 2 + |a₀ * b₀|) - 8 * η ≤ M)
    (he : 1023 / 1024 * (2 * (2 * (r : ℝ) + 20) * u * M + 4 * (4 * r + 16) * η) - η ≤ e)
    (hρ : |ρ - (w' + e)| ≤ u * |w' + e| + η) {x y : ℝ}
    (hxy : ∀ i, -(D i ^ 2 / 4) ≤ x * y ∧ x * y ≤ S i ^ 2 / 4) : -- --- CONCL ---
    |(a₀ + x) * (b₀ + y) - (b₀ * (a₀ + x) + a₀ * (b₀ + y) + o)| ≤ ρ := by -- --- PROOF ---
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hru : 0 ≤ (r : ℝ) * u := by positivity
  have hrη : 0 ≤ (r : ℝ) * η := by positivity
  set K := ((r : ℝ) + 6) * u with hK
  set ζ := (6 * (r : ℝ) + 12) * η with hz
  have hK1 : K ≤ 1 / 2048 := by linarith
  have huK : 6 * u ≤ K := by linarith
  have hζ : 0 ≤ ζ := by positivity
  have hζK : ζ ≤ K / 128 := by
    have := mul_le_mul_of_nonneg_left hηu (by positivity : 0 ≤ 6 * (r : ℝ) + 12)
    linarith
  -- the ends of both scales
  have eH := fun i => aux_end hu huK hη hK1 hζ hζK (hS0 i) (hS i) (hS' i) (hSq i) (hH i)
  have eL := fun i => aux_end hu huK hη hK1 hζ hζK (hD0 i) (hD i) (hD' i) (hDq i) (hL i)
  have q := fun i => sq_nonneg (T i)
  have hK0 : 0 ≤ K := by positivity
  -- the better ends, then the line
  obtain ⟨hh, hl, up, lo⟩ := aux_better hK0 (q 0) (q 1) (eH 0) (eH 1) (eL 0) (eL 1) (hxy 0) (hxy 1)
  exact aux_close hu hη hr r0 (add_nonneg (q 0) (q 1)) hK hz hh hl up lo hp hp' hg ho hw hw' hM he
    hρ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

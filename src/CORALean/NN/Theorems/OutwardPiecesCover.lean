module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The computed pieces of an interval cover it

An interval with center `x` and radius `r` is cut into `k` pieces with the radius `r / k` and the
centers `x - r + (2 p + 1) r / k`. To nearest, the centers and the radius move a little; raised by
the outward error of `|x| + 2 r`, the pieces cover the interval. The rounding of `r / k` counts up
to `2 k` times in a center, so the absolute part of the error grows with `k`.

## Inputs
* `u` – relative error of an operation
* `η` – absolute error of an operation, the least normal number
* `k` – number of pieces
* `x` – center
* `r` – radius
* `b` – computed lower end
* `w` – computed radius of a piece before it is raised
* `M` – computed sizes
* `e` – computed error
* `w'` – computed raised radius of a piece
* `m` – computed distances of the centers from the lower end
* `c` – computed centers
* `z` – point of the interval

## Hypotheses
* `hu` – the relative error is not negative
* `hu1` – the relative error is small
* `hη` – the absolute error is not negative
* `hk` – there is a piece
* `hr` – the interval is not a point
* `hb` – `b` is rounded
* `hw` – `w` is rounded
* `hm` – the distances are rounded
* `hc` – the centers are rounded
* `hM` – `M` is `|x| + 2 r`, up to a few roundings
* `he` – `e` is `2 (6 + 4) u M + 4 (k + 6) η`, up to its own rounding and a flush to zero
* `hw'` – `w'` is `w + e`, rounded
* `hz` – the point is in the interval

## Conclusion
* one of the pieces holds the point
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The exact pieces cover the interval. -/
private theorem aux_cover {r y : ℝ} {k : ℕ} (hr : 0 < r) (hk : 0 < k) (h0 : 0 ≤ y)
    (h1 : y ≤ 2 * r) : -- --- CONCL ---
    ∃ p < k, |y - (2 * p + 1) * (r / k)| ≤ r / k := by -- --- PROOF ---
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ : ∃ w, w = r / k := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have hkw : k * w = r := by rw [hw]; field_simp
  rw [← hw]
  -- the last piece holds the upper end
  rcases lt_or_ge y (2 * r) with h2 | h2
  · refine ⟨⌊y / (2 * w)⌋₊, (Nat.floor_lt (by positivity)).2 ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]
      linarith
    · have a := Nat.floor_le (a := y / (2 * w)) (by positivity)
      have b := Nat.lt_floor_add_one (y / (2 * w))
      rw [le_div_iff₀ (by positivity)] at a
      rw [div_lt_iff₀ (by positivity)] at b
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine ⟨k - 1, by omega, ?_⟩
    rw [Nat.cast_sub hk, Nat.cast_one, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- The rounding of a piece's center. -/
private theorem aux_center {u η x r k w b w' m c n : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096)
    (hη : 0 ≤ η) (hr : 0 ≤ r) (hkw : k * w = r) (hw0 : 0 ≤ w) (hn0 : 0 ≤ n)
    (hn : n ≤ 2 * k) (hb : |b - (x - r)| ≤ u * |x - r| + η) (hw : |w' - w| ≤ u * |w| + η)
    (hm : |m - w' * n| ≤ u * |w' * n| + η)
    (hc : |c - (b + m)| ≤ u * |b + m| + η) : -- --- CONCL ---
    |c - (x - r + w * n)| ≤ 9 * (u * (|x| + 2 * r))
      + (21 / 10 * k + 7 / 2) * η := by -- --- PROOF ---
  have S0 : 0 ≤ |x| + 2 * r := by positivity
  have uS := mul_le_mul_of_nonneg_right hu1 S0
  have uS0 := mul_nonneg hu S0
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  have kη : 0 ≤ k * η := mul_nonneg (by linarith) hη
  have ukη := mul_le_mul_of_nonneg_right hu1 kη
  rw [abs_of_nonneg hw0] at hw
  -- the exact product is at most the length of the interval
  have p0 := mul_nonneg hw0 hn0
  have p1 : w * n ≤ 2 * r := by linarith [mul_le_mul_of_nonneg_left hn hw0]
  -- the lower end
  have b1 := mul_le_mul_of_nonneg_left (abs_sub x r) hu
  rw [abs_of_nonneg hr] at b1
  have b2 : |b - (x - r)| ≤ u * (|x| + 2 * r) + η := by linarith [mul_nonneg hu hr]
  -- the width, times an odd number
  have d1 : |w' * n - w * n| ≤ u * (2 * r) + 2 * k * η := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hn0]
    have a := mul_le_mul_of_nonneg_right hw hn0
    have a2 := mul_le_mul_of_nonneg_left p1 hu
    have a3 := mul_le_mul_of_nonneg_left hn hη
    linarith
  have ur := mul_nonneg hu hr
  have ux := mul_nonneg hu (abs_nonneg x)
  have d2 : |w' * n| ≤ 5 / 2 * (|x| + 2 * r) + 2 * k * η := by
    have a := abs_sub_abs_le_abs_sub (w' * n) (w * n)
    rw [abs_of_nonneg p0] at a
    linarith [abs_nonneg x]
  have d3 := mul_le_mul_of_nonneg_left d2 hu
  have d4 : |m - w * n| ≤ 7 / 2 * (u * (|x| + 2 * r)) + (2001 / 1000 * k + 1) * η := by
    have a := abs_add_le (m - w' * n) (w' * n - w * n)
    rw [sub_add_sub_cancel] at a
    linarith
  -- the last sum
  have e1 : |b + m - (x - r + w * n)| ≤ 9 / 2 * (u * (|x| + 2 * r))
      + (2001 / 1000 * k + 2) * η := by
    have a := abs_add_le (b - (x - r)) (m - w * n)
    rw [show b - (x - r) + (m - w * n) = b + m - (x - r + w * n) by ring] at a
    linarith
  have e2 : |x - r + w * n| ≤ |x| + 2 * r := by
    have q := abs_le.1 (le_refl |x|)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e3 : |b + m| ≤ 2 * (|x| + 2 * r) + (2001 / 1000 * k + 2) * η := by
    have a := abs_sub_abs_le_abs_sub (b + m) (x - r + w * n)
    linarith
  have e4 := mul_le_mul_of_nonneg_left e3 hu
  have a := abs_add_le (c - (b + m)) (b + m - (x - r + w * n))
  rw [sub_add_sub_cancel] at a
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem outwardPieces_cover {u η : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 4096) (hη : 0 ≤ η) {k : ℕ}
    (hk : 0 < k) {x r b w M e w' : ℝ} {m c : ℕ → ℝ} (hr : 0 < r)
    (hb : |b - (x - r)| ≤ u * |x - r| + η) (hw : |w - r / k| ≤ u * |r / k| + η)
    (hm : ∀ p < k, |m p - w * (2 * p + 1)| ≤ u * |w * (2 * p + 1)| + η)
    (hc : ∀ p < k, |c p - (b + m p)| ≤ u * |b + m p| + η)
    (hM : 4094 / 4096 * (|x| + 2 * r) - 2 * η ≤ M)
    (he : 1023 / 1024 * (2 * (6 + 4) * u * M + 4 * ((k : ℝ) + 6) * η) - η ≤ e)
    (hw' : |w' - (w + e)| ≤ u * |w + e| + η) {z : ℝ} (hz : |z - x| ≤ r) : -- --- CONCL ---
    ∃ p < k, |z - c p| ≤ w' := by -- --- PROOF ---
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  have q := abs_le.1 hz
  obtain ⟨p, hp, h⟩ := aux_cover (y := z - (x - r)) hr hk (by linarith) (by linarith)
  have hp1 : (p : ℝ) + 1 ≤ k := by exact_mod_cast hp
  obtain ⟨v, hv⟩ : ∃ v, v = r / k := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have hkv : k * v = r := by rw [hv]; field_simp
  have vr : v ≤ r := by linarith [mul_le_mul_of_nonneg_right k1 v0]
  rw [← hv] at h hw
  have hcen := aux_center (n := 2 * p + 1) hu hu1 hη hr.le hkv v0 (by positivity) (by linarith) hb
    hw (hm p hp) (hc p hp)
  refine ⟨p, hp, ?_⟩
  -- the error from the computed sizes
  have S0 : 0 ≤ |x| + 2 * r := by positivity
  have s1 := mul_le_mul_of_nonneg_left hM hu
  have s2 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu S0)
  have uη := mul_le_mul_of_nonneg_right hu1 hη
  have kη := mul_nonneg k0.le hη
  have uS0 := mul_nonneg hu S0
  have hE : 19 * (u * (|x| + 2 * r)) + (39 / 10 * k + 22) * η ≤ e := by linarith
  have e0 : 0 ≤ e := le_trans (by positivity) hE
  -- the raised radius
  rw [abs_of_nonneg v0] at hw
  have uv : u * v ≤ u * (|x| + 2 * r) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) hu
  have t1 : |w + e| ≤ v + (u * v + η) + e := by
    have a := abs_add_le w e
    rw [abs_of_nonneg e0] at a
    linarith [(abs_le.1 hw).2, abs_sub_abs_le_abs_sub w v, abs_of_nonneg v0]
  have t2 := mul_le_mul_of_nonneg_left t1 hu
  have t3 := mul_le_mul_of_nonneg_right hu1 e0
  have t4 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu v0)
  have t5 : v + 9 * (u * (|x| + 2 * r)) + (21 / 10 * k + 7 / 2) * η ≤ w' := by
    linarith [(abs_le.1 hw').1, (abs_le.1 hw).1]
  have a := abs_add_le (z - (x - r) - (2 * p + 1) * v) (x - r + v * (2 * p + 1) - c p)
  rw [show z - (x - r) - (2 * (p : ℝ) + 1) * v + (x - r + v * (2 * p + 1) - c p) = z - c p by ring,
    abs_sub_comm (x - r + v * (2 * (p : ℝ) + 1))] at a
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

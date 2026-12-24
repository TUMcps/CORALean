module

public import CORALean.Global.Float.FormatUnits
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Knuth's two-sum is exact

After the rounded sum `s = a + b`, the five operations `t = s - a`, `u = s - t`, `w = a - u`, `v =
b - t`, `r = w + v`, each rounded to nearest with any rule for ties, give the error `a + b - s` of
the sum without rounding, in every format of two bits and more with gradual underflow. CORA.cpp's
`add_up` (`scalar_interval.h`) moves the sum up where it is positive. Where the first difference is
exact (Dekker: `|b| ≤ |a|`) the others are; else `s`, `-a` are in that case, and the last
difference is a multiple of a unit it has few of.

## Inputs
* `a` – first summand
* `b` – second summand
* `s` – rounded sum
* `t` – rounded `s - a`
* `u` – rounded `s - t`
* `v` – rounded `b - t`
* `w` – rounded `a - u`
* `r` – rounded `w + v`

## Hypotheses
* `hp` – at least two bits
* `ha` – `a` is a number of the format
* `hb` – `b` is one
* `hs` – `s` is nearest to `a + b`
* `ht` – `t` is nearest to `s - a`
* `hu` – `u` is nearest to `s - t`
* `hw` – `w` is nearest to `a - u`
* `hv` – `v` is nearest to `b - t`
* `hr` – `r` is nearest to `w + v`

## Conclusion
* `r` is the error of the rounded sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {p : ℕ} {emin : ℤ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A number of the format as large as `2 ^ p` units is a multiple of two units. -/
private theorem aux_large (hp : 1 ≤ p) {e : ℤ} {x : ℚ} (hx : IsFormat p emin x)
    (h : 2 ^ p * 2 ^ e ≤ |x|) : -- --- CONCL ---
    IsUnitMultiple (e + 1) x := by -- --- PROOF ---
  obtain ⟨m, e', he', hm, rfl⟩ := hx
  rcases le_or_gt (e + 1) e' with hee | hee
  · exact IsUnitMultiple.mono hee ⟨m, rfl⟩
  have hle : (2 : ℚ) ^ e' ≤ 2 ^ e := zpow_le_zpow_right₀ one_le_two (by omega)
  rw [abs_mul, abs_of_pos (two_zpow_pos e')] at h
  have hm' : |(m : ℚ)| ≤ 2 ^ p := by exact_mod_cast hm
  have hpp : (0 : ℚ) < 2 ^ p := by positivity
  -- then the units agree and the count is `2 ^ p`
  have h1 : (2 : ℚ) ^ e ≤ 2 ^ e' := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_right hm' (two_zpow_pos e').le, mul_lt_mul_of_pos_left hlt hpp]
  have he : e' = e := (zpow_right_injective₀ two_pos (by norm_num : (2:ℚ) ≠ 1)) (le_antisymm hle h1)
  subst he
  have h2 : |m| = 2 ^ p := by
    refine le_antisymm hm ?_
    have := le_of_mul_le_mul_right h (two_zpow_pos e')
    exact_mod_cast this
  have h3 : (2 : ℤ) ∣ m := by
    rw [← dvd_abs, h2]
    exact dvd_pow_self 2 (by omega)
  obtain ⟨n, rfl⟩ := h3
  refine ⟨n, ?_⟩
  rw [zpow_add_one₀ two_ne_zero]
  push_cast
  ring

/-- The number nearest to one of `2 ^ p` units or more has as many. -/
private theorem aux_near_large {x r : ℚ} (h : IsNearest p emin x r) {e : ℤ} (he : emin ≤ e)
    (hx : 2 ^ p * 2 ^ e ≤ |x|) : -- --- CONCL ---
    2 ^ p * 2 ^ e ≤ |r| := by -- --- PROOF ---
  by_contra hlt
  push Not at hlt
  have hpos : (0 : ℚ) < 2 ^ p * 2 ^ e := mul_pos (by positivity) (two_zpow_pos e)
  have hf : IsFormat p emin (2 ^ p * 2 ^ e) := ⟨2 ^ p, e, he, by simp, by push_cast; ring⟩
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    have := h.le _ hf
    rw [abs_of_nonpos (by linarith : (2 : ℚ) ^ p * 2 ^ e - x ≤ 0),
      abs_of_nonpos (by linarith [(abs_lt.mp hlt).2] : r - x ≤ 0)] at this
    linarith [(abs_lt.mp hlt).2]
  · rw [abs_of_nonpos h0] at hx
    have := h.le _ (IsFormat.neg hf)
    rw [abs_of_nonneg (by linarith : 0 ≤ -((2 : ℚ) ^ p * 2 ^ e) - x),
      abs_of_nonneg (by linarith [(abs_lt.mp hlt).1] : 0 ≤ r - x)] at this
    linarith [(abs_lt.mp hlt).1]

/-- The number nearest to a multiple of a unit is one. -/
private theorem aux_near_mult (hp : 1 ≤ p) {x r : ℚ} (h : IsNearest p emin x r) {e : ℤ}
    (he : emin ≤ e)
    (hx : IsUnitMultiple e x) : IsUnitMultiple e r := by
  rcases le_total |x| (2 ^ p * 2 ^ e) with hl | hl
  · rwa [h.eq_self (IsUnitMultiple.isFormat he hx hl)]
  · exact IsUnitMultiple.mono (by omega) (aux_large hp h.format (aux_near_large h he hl))

/-- Two numbers of the format, the smaller one within `2 ^ p` of its units, which measure both. -/
private theorem aux_units {a b : ℚ} (ha : IsFormat p emin a) (hb : IsFormat p emin b)
    (h : |b| ≤ |a|) : -- --- CONCL ---
    ∃ e, emin ≤ e ∧ IsUnitMultiple e a ∧ IsUnitMultiple e b ∧ |b|
      ≤ 2 ^ p * 2 ^ e := by -- --- PROOF ---
  obtain ⟨m, e, he, hm, rfl⟩ := ha
  obtain ⟨n, f, hf, hn, rfl⟩ := hb
  have hm' : |(m : ℚ)| ≤ 2 ^ p := by exact_mod_cast hm
  have hn' : |(n : ℚ)| ≤ 2 ^ p := by exact_mod_cast hn
  rcases le_total e f with hef | hef
  · refine ⟨e, he, ⟨m, rfl⟩, IsUnitMultiple.mono hef ⟨n, rfl⟩, h.trans ?_⟩
    rw [abs_mul, abs_of_pos (two_zpow_pos e)]
    exact mul_le_mul_of_nonneg_right hm' (two_zpow_pos e).le
  · refine ⟨f, hf, IsUnitMultiple.mono hef ⟨m, rfl⟩, ⟨n, rfl⟩, ?_⟩
    rw [abs_mul, abs_of_pos (two_zpow_pos f)]
    exact mul_le_mul_of_nonneg_right hn' (two_zpow_pos f).le

/-- The error of a rounded sum is a number of the format, at most the smaller summand. -/
private theorem aux_error (hp : 1 ≤ p) {a b s : ℚ} (ha : IsFormat p emin a) (hb : IsFormat p emin b)
    (hs : IsNearest p emin (a + b) s) : -- --- CONCL ---
    IsFormat p emin (a + b - s) ∧ |a + b - s| ≤ |a| ∧ |a + b - s| ≤ |b| := by -- --- PROOF ---
  have h1 : |a + b - s| ≤ |b| := by
    have := hs.le a ha
    rwa [abs_sub_comm s, show a - (a + b) = -b by ring, abs_neg] at this
  have h2 : |a + b - s| ≤ |a| := by
    have := hs.le b hb
    rwa [abs_sub_comm s, show b - (a + b) = -a by ring, abs_neg] at this
  refine ⟨?_, h2, h1⟩
  rcases le_total |b| |a| with h | h
  · obtain ⟨e, he, ma, mb, hl⟩ := aux_units ha hb h
    exact IsUnitMultiple.isFormat he (IsUnitMultiple.sub (IsUnitMultiple.add ma mb)
      (aux_near_mult hp hs he (IsUnitMultiple.add ma mb))) (h1.trans hl)
  · obtain ⟨e, he, mb, ma, hl⟩ := aux_units hb ha h
    exact IsUnitMultiple.isFormat he (IsUnitMultiple.sub (IsUnitMultiple.add ma mb)
      (aux_near_mult hp hs he (IsUnitMultiple.add ma mb))) (h2.trans hl)

/-- The nearest multiple of `2 ^ j` units is within half of them, if it has at most `2 ^ p`. -/
private theorem aux_error_le {j : ℕ} (hj : 1 ≤ j) {e : ℤ} (he : emin ≤ e) {x r : ℚ}
    (h : IsNearest p emin x r)
    (hx : |x| ≤ 2 ^ p * 2 ^ (e + j)) : -- --- CONCL ---
    |x - r| ≤ 2 ^ (e + j) / 2 := by -- --- PROOF ---
  have hg := two_zpow_pos (e + j)
  -- the nearest count
  set k : ℤ := round (x / 2 ^ (e + j)) with hk
  have h1 : |x / 2 ^ (e + j) - k| ≤ 1 / 2 := abs_sub_round _
  have h2 : |(k : ℚ) * 2 ^ (e + j) - x| ≤ 2 ^ (e + j) / 2 := by
    have : (k : ℚ) * 2 ^ (e + j) - x = -(x / 2 ^ (e + j) - k) * 2 ^ (e + j) := by
      field_simp
      ring
    rw [this, abs_mul, abs_neg, abs_of_pos hg]
    nlinarith
  -- it is a number of the format
  have hf : IsFormat p emin (k * 2 ^ (e + j)) := by
    refine ⟨k, e + j, by omega, ?_, rfl⟩
    have h3 : |x / 2 ^ (e + j)| ≤ ((2 ^ p : ℤ) : ℚ) := by
      rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
      push_cast
      exact hx
    rw [abs_le] at h3 ⊢
    rw [hk, round_eq]
    constructor
    · exact Int.le_floor.mpr (by push_cast at h3 ⊢; linarith [h3.1])
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast at h3 ⊢; linarith [h3.2]))
  rw [abs_sub_comm]
  exact (h.le _ hf).trans h2

/-- Dekker: the rounded sum less the larger summand is a number of the format. -/
private theorem aux_fast (hp : 1 ≤ p) {a b s : ℚ} (ha : IsFormat p emin a) (hb : IsFormat p emin b)
    (h : |b| ≤ |a|) (hs : IsNearest p emin (a + b) s) : -- --- CONCL ---
    IsFormat p emin (s - a) := by -- --- PROOF ---
  obtain ⟨e, he, ma, mb, hl⟩ := aux_units ha hb h
  have mab := IsUnitMultiple.add ma mb
  have hu := two_zpow_pos e
  have hpp : (0 : ℚ) < 2 ^ p := by positivity
  have h1 := (aux_error hp ha hb hs).2.2
  rcases le_or_gt |s - a| (2 ^ p * 2 ^ e) with hsa | hsa
  · exact IsUnitMultiple.isFormat he (IsUnitMultiple.sub (aux_near_mult hp hs he mab) ma) hsa
  have hu1 : (2 : ℚ) ^ (e + 1) = 2 * 2 ^ e := by rw [zpow_add_one₀ two_ne_zero]; ring
  -- the sum is large, so it is a multiple of two units
  have hab : 2 ^ p * 2 ^ e ≤ |a + b| := by
    by_contra hlt
    push Not at hlt
    have := hs.eq_self (IsUnitMultiple.isFormat he mab hlt.le)
    rw [this, show a + b - a = b by ring] at hsa
    linarith
  have ms := aux_large hp hs.format (aux_near_large hs he hab)
  have key : IsUnitMultiple (e + 1) a → IsFormat p emin (s - a) := fun ma' => by
    refine IsUnitMultiple.isFormat (by omega) (IsUnitMultiple.sub ms ma') ?_
    have : s - a = b - (a + b - s) := by ring
    rw [this, hu1]
    calc |b - (a + b - s)| ≤ |b| + |a + b - s| := abs_sub _ _
      _ ≤ _ := by linarith
  rcases le_or_gt (2 ^ p * 2 ^ e) |a| with hal | hal
  · exact key (aux_large hp ha hal)
  -- else both are below `2 ^ p` units, and the rounding costs at most one
  exfalso
  have hbl : |b| ≤ (2 ^ p - 1) * 2 ^ e := by
    obtain ⟨k, hk⟩ := mb
    have h2 : |b| < 2 ^ p * 2 ^ e := h.trans_lt hal
    rw [hk, abs_mul, abs_of_pos hu] at h2 ⊢
    have h3 := lt_of_mul_lt_mul_right h2 hu.le
    refine mul_le_mul_of_nonneg_right ?_ hu.le
    have h4 : |k| < 2 ^ p := by exact_mod_cast h3
    have h5 : |k| ≤ 2 ^ p - 1 := by omega
    exact_mod_cast h5
  have h2 := aux_error_le (j := 1) le_rfl he hs (by
    push_cast
    rw [hu1]
    linarith [abs_add_le a b])
  push_cast at h2
  rw [hu1] at h2
  have : s - a = b - (a + b - s) := by ring
  rw [this] at hsa
  linarith [abs_sub b (a + b - s)]


-- =======================================  MAIN THEOREM  ======================================= --

theorem twoSum_exact (hp : 2 ≤ p) {a b s t u v w r : ℚ} (ha : IsFormat p emin a)
    (hb : IsFormat p emin b) (hs : IsNearest p emin (a + b) s) (ht : IsNearest p emin (s - a) t)
    (hu : IsNearest p emin (s - t) u) (hw : IsNearest p emin (a - u) w)
    (hv : IsNearest p emin (b - t) v) (hr : IsNearest p emin (w + v) r) : -- --- CONCL ---
    r = a + b - s := by -- --- PROOF ---
  have hp1 : 1 ≤ p := by omega
  have herr := aux_error hp1 ha hb hs
  -- where the first difference is exact, the rest is
  have exact₁ : IsFormat p emin (s - a) → r = a + b - s := fun h => by
    have e1 := ht.eq_self h
    subst e1
    have e2 := hu.eq_self (by rwa [sub_sub_cancel])
    rw [sub_sub_cancel] at e2
    rw [e2] at hw
    have e3 := hw.eq_self (by rw [sub_self]; exact isFormat_zero)
    rw [sub_self] at e3
    subst e3
    have e4 := hv.eq_self (by rw [show b - (s - a) = a + b - s by ring]; exact herr.1)
    subst e4
    have e5 := hr.eq_self (by
      rw [show 0 + (b - (s - a)) = a + b - s by ring]; exact herr.1)
    rw [e5]
    ring
  -- so for a second summand no larger than the first
  rcases le_total |b| |a| with h | h
  · exact exact₁ (aux_fast hp1 ha hb h hs)
  obtain ⟨e, he, mb, ma, hl⟩ := aux_units hb ha h
  have mab := IsUnitMultiple.add ma mb
  have hg := two_zpow_pos e
  rcases le_total |a| |s| with has | has
  swap
  · -- 1. a sum no larger than the smaller summand is exact
    refine exact₁ ?_
    rcases le_or_gt |a + b| (2 ^ p * 2 ^ e) with hab | hab
    · rw [hs.eq_self (IsUnitMultiple.isFormat he mab hab), add_sub_cancel_left]
      exact hb
    · have h1 := aux_near_large hs he hab.le
      have h2 : |a| = 2 ^ p * 2 ^ e := le_antisymm hl (h1.trans has)
      have ms := aux_large hp1 hs.format h1
      have ma' := aux_large hp1 ha h2.ge
      refine IsUnitMultiple.isFormat (by omega) (IsUnitMultiple.sub ms ma') ?_
      rw [zpow_add_one₀ two_ne_zero]
      linarith [abs_sub s a, abs_nonneg s]
  -- 2. else the differences are those of the fast sum of `s` and `-a`
  have hna := IsFormat.neg ha
  have ht' : IsNearest p emin (s + -a) t := by rwa [← sub_eq_add_neg]
  have hna' : |-a| ≤ |s| := by rwa [abs_neg]
  have e2 := hu.eq_self (by
    have := IsFormat.neg (aux_fast hp1 hs.format hna hna' ht')
    rwa [neg_sub] at this)
  subst e2
  have herr' := aux_error hp1 hs.format hna ht'
  have e3 := hw.eq_self (by
    have := IsFormat.neg herr'.1
    rwa [show -(s + -a - t) = a - (s - t) by ring] at this)
  subst e3
  -- the last difference is exact too
  have hbt : IsFormat p emin (b - t) := by
    have mt := aux_near_mult hp1 ht he (IsUnitMultiple.sub (aux_near_mult hp1 hs he mab) ma)
    have hsum : b - t = (a + b - s) + (s + -a - t) := by ring
    have h1 : |b - t| ≤ |a + b - s| + |s + -a - t| := hsum ▸ abs_add_le _ _
    have h2 : |s + -a - t| ≤ |a + b - s| := by
      have := ht'.le b hb
      rwa [abs_sub_comm t, show b - (s + -a) = a + b - s by ring] at this
    rcases le_or_gt |b - t| (2 ^ p * 2 ^ e) with hs1 | hs1
    · exact IsUnitMultiple.isFormat he (IsUnitMultiple.sub mb mt) hs1
    -- the error is above `2 ^ (p - 1)` units, so the sum is above `2 ^ (p + 2)`
    have hp4 : (4 : ℚ) ≤ 2 ^ p := by
      calc (4 : ℚ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
    have hbig : 2 ^ p * 2 ^ (e + (2 : ℕ)) < |a + b| := by
      by_contra hle
      push Not at hle
      have h3 := aux_error_le (j := 2) (by norm_num) he hs hle
      have h4 : (2 : ℚ) ^ (e + (2 : ℕ)) = 4 * 2 ^ e := by
        rw [zpow_add₀ two_ne_zero]; norm_num; ring
      rw [h4] at h3
      nlinarith
    have h4 : (2 : ℚ) ^ (e + (2 : ℕ)) = 4 * 2 ^ e := by
      rw [zpow_add₀ two_ne_zero]; norm_num; ring
    rw [h4] at hbig
    -- then `b` and `t` are large too
    have hb3 : 3 * (2 ^ p * 2 ^ e) < |b| := by linarith [abs_add_le a b]
    have hea := herr.2.1
    have hbt2 : |b - t| ≤ 2 * (2 ^ p * 2 ^ e) := by linarith
    have hpos : (0 : ℚ) < 2 ^ p * 2 ^ e := mul_pos (by positivity) hg
    have ht1 : 2 ^ p * 2 ^ e ≤ |t| := by
      have := abs_sub_abs_le_abs_sub b t
      linarith
    refine IsUnitMultiple.isFormat (by omega) (IsUnitMultiple.sub (aux_large hp1 hb (by linarith))
      (aux_large hp1 ht.format ht1)) ?_
    rw [zpow_add_one₀ two_ne_zero]
    linarith
  -- all differences exact, their sum is the error
  have e4 := hv.eq_self hbt
  subst e4
  have e5 := hr.eq_self (by
    rw [show a - (s - t) + (b - t) = a + b - s by ring]; exact herr.1)
  rw [e5]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

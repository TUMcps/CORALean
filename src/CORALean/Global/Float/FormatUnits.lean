module

public import CORALean.Global.Float.FormatNearest
public import CORALean.Global.Float.IsUnitMultiple

@[expose] public section

/-!
# Multiples of a unit in a binary format

A multiple of `2 ^ e` of at most `2 ^ p` units is a number of the format, and every number of the
format is a multiple of the least unit; multiples add, subtract and stay multiples of a smaller
unit.

## Inputs
* `e` – exponent of the unit

## Hypotheses
* none

## Conclusion
* the unit is positive, and its multiples add, subtract and fit the format
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


variable {p : ℕ} {emin : ℤ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A unit is positive. -/
theorem two_zpow_pos (e : ℤ) : (0 : ℚ) < 2 ^ e := zpow_pos two_pos _

/-- A multiple of a unit is one of every smaller unit. -/
theorem IsUnitMultiple.mono {e e' : ℤ} (h : e ≤ e') {x : ℚ}
    (hx : IsUnitMultiple e' x) : -- --- CONCL ---
    IsUnitMultiple e x := by -- --- PROOF ---
  obtain ⟨k, rfl⟩ := hx
  refine ⟨k * 2 ^ (e' - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Int.toNat_of_nonneg (by omega)]
  congr 2
  ring

/-- The sum of two multiples is one. -/
theorem IsUnitMultiple.add {e : ℤ} {x y : ℚ} (hx : IsUnitMultiple e x) (hy : IsUnitMultiple e y) :
    IsUnitMultiple e (x + y) := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  exact ⟨k + l, by push_cast; ring⟩

/-- The negation of a multiple is one. -/
theorem IsUnitMultiple.neg {e : ℤ} {x : ℚ} (hx : IsUnitMultiple e x) : IsUnitMultiple e (-x) := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨-k, by push_cast; ring⟩

/-- The difference of two multiples is one. -/
theorem IsUnitMultiple.sub {e : ℤ} {x y : ℚ} (hx : IsUnitMultiple e x) (hy : IsUnitMultiple e y) :
    IsUnitMultiple e (x - y) := by
  rw [sub_eq_add_neg]
  exact IsUnitMultiple.add hx (IsUnitMultiple.neg hy)

/-- A multiple of at most `2 ^ p` units is a number of the format. -/
theorem IsUnitMultiple.isFormat {e : ℤ} (he : emin ≤ e) {x : ℚ} (hx : IsUnitMultiple e x)
    (h : |x| ≤ 2 ^ p * 2 ^ e) : IsFormat p emin x := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨k, e, he, ?_, rfl⟩
  rw [abs_mul, abs_of_pos (two_zpow_pos e)] at h
  exact_mod_cast le_of_mul_le_mul_right h (two_zpow_pos e)

/-- The format is symmetric. -/
theorem IsFormat.neg {x : ℚ} (hx : IsFormat p emin x) : IsFormat p emin (-x) := by
  obtain ⟨m, e, he, hm, rfl⟩ := hx
  exact ⟨-m, e, he, by rwa [abs_neg], by push_cast; ring⟩

/-- `0` is a number of every format. -/
theorem isFormat_zero : IsFormat p emin 0 := ⟨0, emin, le_rfl, by simp, by simp⟩

/-- A number of the format is a multiple of its least unit. -/
theorem IsFormat.isUnitMultiple {x : ℚ} (h : IsFormat p emin x) : IsUnitMultiple emin x := by
  obtain ⟨m, e, he, -, rfl⟩ := h
  exact IsUnitMultiple.mono he ⟨m, rfl⟩

/-- A number of the format is its own nearest one. -/
theorem IsNearest.eq_self {x r : ℚ} (h : IsNearest p emin x r) (hx : IsFormat p emin x) :
    r = x := by
  have := h.le x hx
  rw [sub_self, abs_zero] at this
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

/-- Rounding to nearest is symmetric. -/
theorem IsNearest.neg {x r : ℚ} (h : IsNearest p emin x r) : IsNearest p emin (-x) (-r) := by
  refine ⟨IsFormat.neg h.format, fun y hy => ?_⟩
  have := h.le _ (IsFormat.neg hy)
  rwa [show -r - -x = -(r - x) by ring, abs_neg, show y - -x = -(-y - x) by ring, abs_neg]

/-- The least number above, negated. -/
theorem IsLeastAbove.neg {x r : ℚ} (h : IsLeastAbove p emin x r) :
    IsGreatestBelow p emin (-x) (-r) :=
  ⟨IsFormat.neg h.1, neg_le_neg h.2.1, fun y hy hyx => by
    linarith [h.2.2 _ (IsFormat.neg hy) (by linarith)]⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

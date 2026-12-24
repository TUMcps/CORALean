module

public import CORALean.Global.Float.Instances.Dyadic.Dyadic
public import CORALean.Global.Float.LeadingExponent
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The nearest number of a binary format to a rational

`nearestAt p emin q`: `p` bits from the leading one, fewer near zero, down to the unit `2 ^ emin`,
rounded to nearest with ties to even, as mantissa and exponent. The doubles are `p = 53`,
`emin = -1074` (`nearestDyadic`), the floats of 32 bits `p = 24`, `emin = -149`. A sum of time steps
held exactly in ℚ is shown this way. The error is at most `|q| / 2 ^ p`, or `2 ^ (emin - 1)` near
zero (`abs_nearestAt_sub_le`). The largest number of the format is not tested here.

## Inputs
* `p` – bits of the mantissa
* `emin` – exponent of the smallest unit
* `q` – rational

## Output
* the nearest number of the format
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.5
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The nearest number to `q` of `p` bits and units from `2 ^ emin` on, ties to even. -/
def nearestAt (p : ℕ) (emin : ℤ) (q : ℚ) : Dyadic p :=
  if q = 0 then ⟨0, 0⟩ else
    -- the unit in the last place, and the count of units
    let ulp : ℤ := max (leadingExponent q - (p - 1)) emin
    let units : ℚ := |q| / (2 : ℚ) ^ ulp
    let floor : ℤ := ⌊units⌋
    let frac : ℚ := units - floor
    let rounded : ℤ :=                                               -- ties to even
      if frac < 1 / 2 then floor else if 1 / 2 < frac then floor + 1
      else if floor % 2 = 0 then floor else floor + 1
    ⟨if q < 0 then -rounded else rounded, ulp⟩

/-- The nearest double to `q`, ties to even. -/
def nearestDyadic (q : ℚ) : Dyadic 53 := nearestAt 53 (-1074) q

/-- `2` to the leading exponent is at most the number. -/
private theorem two_zpow_leadingExponent_le {q : ℚ} (hq : q ≠ 0) : -- --- CONCL ---
    (2 : ℚ) ^ leadingExponent q ≤ |q| := by -- --- PROOF ---
  simp only [leadingExponent]
  split_ifs with h
  · exact h
  · have hn : ((2 ^ Nat.log2 q.num.natAbs : ℕ) : ℚ) ≤ q.num.natAbs := by
      exact_mod_cast Nat.log2_self_le (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))
    have hd : (q.den : ℚ) < ((2 ^ (Nat.log2 q.den + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.lt_log2_self
    -- the number is its numerator over its denominator
    have hd0 : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have habs : |q| = q.num.natAbs / q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      conv_lhs => rw [← Rat.num_div_den q]
      rw [abs_div, abs_of_pos hd0]
    rw [habs, le_div_iff₀ hd0, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_natCast, zpow_one]
    push_cast at hn hd
    rw [pow_succ] at hd
    have hp : (0 : ℚ) < 2 ^ Nat.log2 q.den := by positivity
    calc (2 : ℚ) ^ Nat.log2 q.num.natAbs / 2 ^ Nat.log2 q.den / 2 * q.den
        ≤ 2 ^ Nat.log2 q.num.natAbs / 2 ^ Nat.log2 q.den / 2 * (2 ^ Nat.log2 q.den * 2) := by
          gcongr
      _ = 2 ^ Nat.log2 q.num.natAbs := by field_simp
      _ ≤ _ := hn

/-- The nearest number of a format is within half a unit of its last place. -/
theorem abs_nearestAt_sub_le (p : ℕ) (emin : ℤ) (q : ℚ) : -- --- CONCL ---
    |(nearestAt p emin q).mantissa * (2 : ℚ) ^ (nearestAt p emin q).exponent - q| ≤
      max (|q| / 2 ^ p) (2 ^ (emin - 1)) := by -- --- PROOF ---
  by_cases hq : q = 0
  · subst hq
    refine le_trans (le_of_eq ?_) (le_max_of_le_right (zpow_nonneg zero_le_two _))
    simp [nearestAt]
  -- the unit in the last place is at most the bound, doubled
  set ulp : ℤ := max (leadingExponent q - (p - 1)) emin with hulp
  have hu : (0 : ℚ) < 2 ^ ulp := zpow_pos two_pos _
  have hbound : (2 : ℚ) ^ ulp / 2 ≤ max (|q| / 2 ^ p) (2 ^ (emin - 1)) := by
    rcases max_choice (leadingExponent q - (p - 1)) emin with h | h
    · refine le_max_of_le_left ?_
      rw [hulp, h, zpow_sub₀ two_ne_zero]
      have := two_zpow_leadingExponent_le hq
      rw [div_div, show (2 : ℚ) ^ ((p : ℤ) - 1) * 2 = 2 ^ p by
        rw [zpow_sub_one₀ two_ne_zero, zpow_natCast]; field_simp]
      gcongr
    · refine le_max_of_le_right (le_of_eq ?_)
      rw [hulp, h, zpow_sub₀ two_ne_zero, zpow_one]
  refine le_trans ?_ hbound
  -- the count of units is rounded by at most a half
  set units : ℚ := |q| / 2 ^ ulp with hunits
  have key : ∀ r : ℤ, |(r : ℚ) - units| ≤ 1 / 2 →
      |((if q < 0 then -r else r : ℤ) : ℚ) * 2 ^ ulp - q| ≤ 2 ^ ulp / 2 := by
    intro r hr
    have hq' : |q| = units * 2 ^ ulp := (div_mul_cancel₀ _ hu.ne').symm
    have hr' : |(r : ℚ) * 2 ^ ulp - units * 2 ^ ulp| ≤ 2 ^ ulp / 2 := by
      rw [← sub_mul, abs_mul, abs_of_pos hu]
      nlinarith
    -- with the sign
    split_ifs with h
    · rw [abs_of_neg h] at hq'
      rw [show ((-r : ℤ) : ℚ) * 2 ^ ulp - q = -(r * 2 ^ ulp - units * 2 ^ ulp) by
        push_cast; linarith, abs_neg]
      exact hr'
    · rw [abs_of_nonneg (not_lt.mp h)] at hq'
      rwa [hq']
  -- the two neighbours of the count
  have h0 := Int.floor_le units
  have h1 := Int.lt_floor_add_one units
  simp only [nearestAt, if_neg hq]
  apply key
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith

/-- The nearest double is within half a unit of its last place. -/
theorem abs_nearestDyadic_sub_le (q : ℚ) :
    |(nearestDyadic q).mantissa * (2 : ℚ) ^ (nearestDyadic q).exponent - q| ≤
      max (|q| / 2 ^ 53) (2 ^ (-1075 : ℤ)) :=
  abs_nearestAt_sub_le 53 (-1074) q

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

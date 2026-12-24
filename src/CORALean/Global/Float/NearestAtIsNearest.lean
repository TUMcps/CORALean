module

public import CORALean.Global.Float.CeilAt
public import CORALean.Global.Float.FormatUnits
public import CORALean.Global.Float.Instances.Dyadic.Operations.ToRat
public import CORALean.Global.Float.NearestDyadic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The roundings of a binary format

`nearestAt` gives a number of the format that no other is nearer to `q` than, and `ceilAt` the
least one at or above `q`. Both take a multiple of the unit in the last place; a number of the
format that is none lies below the power of two under `|q|`, which is one.

## Inputs
* `q` – number

## Hypotheses
* `hp` – at least one bit

## Conclusion
* `ceilAt` is the least number above, `nearestAt` a nearest one
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {p : ℕ} {emin : ℤ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `2` to the leading exponent is at most the number, and twice it is above. -/
private theorem aux_lead {q : ℚ} (hq : q ≠ 0) : -- --- CONCL ---
    (2 : ℚ) ^ leadingExponent q ≤ |q| ∧
    |q| < 2 ^ (leadingExponent q + 1) := by -- --- PROOF ---
  have hd0 : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have habs : |q| = q.num.natAbs / q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_pos hd0]
  -- the numerator and the denominator between powers of two
  have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hn : ((2 : ℚ) ^ Nat.log2 q.num.natAbs) ≤ q.num.natAbs := by
    exact_mod_cast Nat.log2_self_le hn0
  have hn' : (q.num.natAbs : ℚ) < 2 ^ (Nat.log2 q.num.natAbs + 1) := by
    exact_mod_cast Nat.lt_log2_self
  have hd : (q.den : ℚ) < 2 ^ (Nat.log2 q.den + 1) := by exact_mod_cast Nat.lt_log2_self
  have hd' : ((2 : ℚ) ^ Nat.log2 q.den) ≤ q.den := by
    exact_mod_cast Nat.log2_self_le q.den_pos.ne'
  set A := Nat.log2 q.num.natAbs
  set B := Nat.log2 q.den
  have hB : (0 : ℚ) < 2 ^ B := by positivity
  have hA : (0 : ℚ) < 2 ^ A := by positivity
  have hlow : (2 : ℚ) ^ ((A : ℤ) - B - 1) ≤ |q| := by
    rw [habs, le_div_iff₀ hd0, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_natCast, zpow_one]
    rw [pow_succ] at hd
    calc (2 : ℚ) ^ A / 2 ^ B / 2 * q.den ≤ 2 ^ A / 2 ^ B / 2 * (2 ^ B * 2) := by gcongr
      _ = 2 ^ A := by field_simp
      _ ≤ _ := hn
  -- and below the next power
  have hup : |q| < (2 : ℚ) ^ ((A : ℤ) - B + 1) := by
    rw [habs, div_lt_iff₀ hd0, zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast,
      zpow_natCast, zpow_one]
    rw [pow_succ] at hn'
    calc (q.num.natAbs : ℚ) < 2 ^ A * 2 := hn'
      _ = 2 ^ A / 2 ^ B * 2 * 2 ^ B := by field_simp
      _ ≤ _ := by gcongr
  simp only [leadingExponent]
  split_ifs with h
  · exact ⟨h, hup⟩
  · exact ⟨hlow, by rw [sub_add_cancel]; exact not_le.mp h⟩

/-- Around `q ≠ 0` the units: `|q|` has at most `2 ^ p`, and a number of the format that is no
multiple of them is below the power of two under `|q|`. -/
private theorem aux_ulp (hp : 1 ≤ p) {q : ℚ} (hq : q ≠ 0) : -- --- CONCL ---
    |q| ≤ 2 ^ p * 2 ^ ulpAt p emin q ∧ ∀ y, IsFormat p emin y → IsUnitMultiple (ulpAt p emin q) y ∨
      (|y| ≤ 2 ^ leadingExponent q
        ∧ IsUnitMultiple (ulpAt p emin q) (2 ^ leadingExponent q)) := by -- --- PROOF ---
  obtain ⟨h1, h2⟩ := aux_lead hq
  constructor
  · refine h2.le.trans ?_
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    refine zpow_le_zpow_right₀ one_le_two ?_
    have := le_max_left (leadingExponent q - ((p : ℤ) - 1)) emin
    unfold ulpAt
    omega
  · rintro y ⟨m, e, he, hm, rfl⟩
    rcases le_or_gt (ulpAt p emin q) e with h | h
    · exact Or.inl (IsUnitMultiple.mono h ⟨m, rfl⟩)
    · -- the unit is then the one of the leading exponent
      have hu : ulpAt p emin q = leadingExponent q - (p - 1) := by
        unfold ulpAt at h ⊢
        rcases max_choice (leadingExponent q - ((p : ℤ) - 1)) emin with h' | h' <;> omega
      refine Or.inr ⟨?_, IsUnitMultiple.mono (e' := leadingExponent q) (by omega) ⟨1, by simp⟩⟩
      have hm' : |(m : ℚ)| ≤ 2 ^ p := by exact_mod_cast hm
      rw [abs_mul, abs_of_pos (two_zpow_pos e)]
      calc |(m : ℚ)| * 2 ^ e ≤ 2 ^ p * 2 ^ e :=
            mul_le_mul_of_nonneg_right hm' (two_zpow_pos e).le
        _ = 2 ^ ((p : ℤ) + e) := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
        _ ≤ _ := zpow_le_zpow_right₀ one_le_two (by omega)


-- =======================================  MAIN THEOREM  ======================================= --

/-- `ceilAt` is the least number of the format at or above `q`. -/
theorem ceilAt_isLeastAbove (hp : 1 ≤ p) (q : ℚ) : -- --- CONCL ---
    IsLeastAbove p emin q (ceilAt p emin q).toRat := by -- --- PROOF ---
  by_cases hq : q = 0
  · subst hq
    have : (ceilAt p emin 0).toRat = 0 := by simp [ceilAt, Dyadic.toRat]
    rw [this]
    exact ⟨isFormat_zero, le_rfl, fun y _ h => h⟩
  obtain ⟨h1, h2⟩ := aux_ulp (emin := emin) hp hq
  obtain ⟨h3, h4⟩ := aux_lead hq
  set U := ulpAt p emin q with hU
  have hu := two_zpow_pos U
  have he : (ceilAt p emin q).toRat = ⌈q / 2 ^ U⌉ * 2 ^ U := by
    simp only [ceilAt, if_neg hq, Dyadic.toRat, ← hU]
  rw [he]
  rw [abs_le] at h1
  -- the least multiple of the unit
  have hleast : ∀ y, IsUnitMultiple U y → q ≤ y → ⌈q / 2 ^ U⌉ * (2 : ℚ) ^ U ≤ y := by
    rintro y ⟨k, rfl⟩ hy
    refine mul_le_mul_of_nonneg_right ?_ hu.le
    exact_mod_cast Int.ceil_le.mpr ((div_le_iff₀ hu).mpr hy)
  have hge : q ≤ ⌈q / 2 ^ U⌉ * (2 : ℚ) ^ U := (div_le_iff₀ hu).mp (Int.le_ceil _)
  refine ⟨IsUnitMultiple.isFormat (e := U) (le_max_right _ _) ⟨_, rfl⟩ (abs_le.mpr ⟨by linarith,
      ?_⟩), hge,
    fun y hy hqy => ?_⟩
  · exact hleast _ ⟨2 ^ p, by push_cast; ring⟩ (by linarith [h1.2])
  · rcases h2 y hy with h | ⟨hy1, hy2⟩
    · exact hleast y h hqy
    · rcases lt_or_gt_of_ne hq with hneg | hpos
      · -- below `0`: up to minus the power of two
        rw [abs_of_neg hneg] at h3
        refine (hleast _ (IsUnitMultiple.neg hy2) (by linarith)).trans ?_
        linarith [(abs_le.mp hy1).1]
      · rw [abs_of_pos hpos] at h3
        have : y = 2 ^ leadingExponent q :=
          le_antisymm ((le_abs_self y).trans hy1) (h3.trans hqy)
        rw [this]
        exact hleast _ hy2 (this ▸ hqy)

/-- `nearestAt` is a number of the format nearest to `q`. -/
theorem nearestAt_isNearest (hp : 1 ≤ p) (q : ℚ) : -- --- CONCL ---
    IsNearest p emin q (nearestAt p emin q).toRat := by -- --- PROOF ---
  by_cases hq : q = 0
  · subst hq
    have : (nearestAt p emin 0).toRat = 0 := by simp [nearestAt, Dyadic.toRat]
    rw [this]
    exact ⟨isFormat_zero, fun y _ => by simp⟩
  obtain ⟨h1, h2⟩ := aux_ulp (emin := emin) hp hq
  obtain ⟨h3, h4⟩ := aux_lead hq
  set U := ulpAt p emin q with hU
  have hu := two_zpow_pos U
  -- a count within a half of `|q|`, with the sign
  obtain ⟨r, hr, he⟩ : ∃ r : ℤ, |(r : ℚ) - |q| / 2 ^ U| ≤ 1 / 2 ∧
      (nearestAt p emin q).toRat = (if q < 0 then -r else r : ℤ) * 2 ^ U := by
    simp only [nearestAt, if_neg hq, Dyadic.toRat]
    refine ⟨_, ?_, rfl⟩
    have h0 := Int.floor_le (|q| / 2 ^ U)
    have h1 := Int.lt_floor_add_one (|q| / 2 ^ U)
    show |(((if |q| / 2 ^ U - ⌊|q| / 2 ^ U⌋ < 1 / 2 then ⌊|q| / 2 ^ U⌋ else
      if 1 / 2 < |q| / 2 ^ U - ⌊|q| / 2 ^ U⌋ then ⌊|q| / 2 ^ U⌋ + 1 else
      if ⌊|q| / 2 ^ U⌋ % 2 = 0 then ⌊|q| / 2 ^ U⌋ else ⌊|q| / 2 ^ U⌋ + 1 : ℤ)) : ℚ) -
        |q| / 2 ^ U| ≤ 1 / 2
    split_ifs <;> rw [abs_le] <;> constructor <;> push_cast <;> linarith
  rw [he]
  -- its distance to `q`, counted in units
  have hx : |((if q < 0 then -r else r : ℤ) : ℚ) * 2 ^ U - q| = |(r : ℚ) - |q| / 2 ^ U| *
      2 ^ U := by
    rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, sub_mul, div_mul_cancel₀ _ hu.ne']
    split_ifs with h
    · rw [abs_of_neg h, abs_sub_comm]
      congr 1
      push_cast
      ring
    · rw [abs_of_nonneg (not_lt.mp h)]
  -- no multiple of the unit is nearer
  have hbest : ∀ y, IsUnitMultiple U y → |((if q < 0 then -r else r : ℤ) : ℚ) * 2 ^ U - q| ≤
      |y - q| := by
    rintro _ ⟨k, rfl⟩
    rw [hx]
    set r' : ℤ := if q < 0 then -r else r with hr'
    rcases eq_or_ne k r' with rfl | hk
    · rw [← hx]
    · have h5 : (1 : ℚ) ≤ |(k : ℚ) - r'| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
      have h6 : |(k : ℚ) * 2 ^ U - q| ≥ |(k : ℚ) - r'| * 2 ^ U - |(r' : ℚ) * 2 ^ U - q| := by
        rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu]
        have := abs_sub_abs_le_abs_sub (((k : ℚ) - r') * 2 ^ U) (-((r' : ℚ) * 2 ^ U - q))
        rw [abs_neg] at this
        refine this.trans (le_of_eq ?_)
        congr 1
        ring
      rw [hx] at h6
      nlinarith
  refine ⟨IsUnitMultiple.isFormat (e := U) (le_max_right _ _) ⟨_, rfl⟩ ?_, fun y hy => ?_⟩
  · -- at most `2 ^ p` units
    rw [abs_mul, abs_of_pos hu]
    refine mul_le_mul_of_nonneg_right ?_ hu.le
    have h5 : |((if q < 0 then -r else r : ℤ) : ℚ)| = |(r : ℚ)| := by
      split_ifs <;> simp
    rw [h5]
    have h6 : |q| / 2 ^ U ≤ 2 ^ p := (div_le_iff₀ hu).mpr h1
    have h7 : 0 ≤ |q| / 2 ^ U := by positivity
    rw [abs_le] at hr
    have h8 : r ≤ 2 ^ p := by
      have : (r : ℚ) < (2 ^ p : ℤ) + 1 := by push_cast; linarith [hr.2]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
    have h9 : 0 ≤ r := by
      have : ((-1 : ℤ) : ℚ) < r := by push_cast; linarith [hr.1]
      have : -1 < r := by exact_mod_cast this
      omega
    rw [abs_of_nonneg (by exact_mod_cast h9)]
    exact_mod_cast h8
  · rcases h2 y hy with h | ⟨hy1, hy2⟩
    · exact hbest y h
    · -- the power of two with the sign of `q` is nearer than `y`
      rcases lt_or_gt_of_ne hq with hneg | hpos
      · rw [abs_of_neg hneg] at h3
        refine (hbest _ (IsUnitMultiple.neg hy2)).trans ?_
        have := (abs_le.mp hy1).1
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_pos hpos] at h3
        refine (hbest _ hy2).trans ?_
        have := (abs_le.mp hy1).2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.DirectedNear
public import CORALean.Global.Float.NearestAtIsNearest
public import CORALean.Global.Float.TwoSumExact

@[expose] public section

/-!
# CORA.cpp's directed rounding is directed

Every primitive of `scalar_interval.h` bounds the exact result, and by the double next to it: the
computed errors have the signs of the exact ones, the two-sum because it is exact, the fused
multiply-adds because the error is a multiple of the least double. Overflow is outside: CORA.cpp
gives NaN there.

## Inputs
* `a` – first double
* `b` – second double

## Hypotheses
* `ha` – `a` is a double
* `hb` – `b` is a double

## Conclusion
* the directed sum is the least double above the exact one, and so for the others
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {p : ℕ} {emin : ℤ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The value of a negated number. -/
private theorem aux_toRat_neg (x : Dyadic p) : x.neg.toRat = -x.toRat := by
  simp [Dyadic.neg, Dyadic.toRat]

/-- The least unit is a number of the format. -/
private theorem aux_format_unit : IsFormat p emin (2 ^ emin) :=
  ⟨1, emin, le_rfl, by simpa using one_le_pow₀ (one_le_two : (1 : ℤ) ≤ 2), by simp⟩

/-- A positive multiple of the least unit is at least one. -/
private theorem aux_unit_le {x : ℚ} (h : IsUnitMultiple emin x) (hx : 0 < x) : -- --- CONCL ---
    2 ^ emin ≤ x := by -- --- PROOF ---
  obtain ⟨k, rfl⟩ := h
  have hu := two_zpow_pos emin
  have h1 : (0 : ℚ) < k := (mul_pos_iff_of_pos_right hu).mp hx
  have h2 : (1 : ℚ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast h1 : 0 < k)
  nlinarith

/-- The sign survives the rounding of a multiple of the least unit. -/
private theorem aux_near_pos {x r : ℚ} (h : IsNearest p emin x r)
    (hx : IsUnitMultiple emin x) : -- --- CONCL ---
    0 < r ↔ 0 < x := by -- --- PROOF ---
  constructor
  · intro hr
    by_contra hn
    push Not at hn
    have := h.le 0 isFormat_zero
    rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at this
    linarith
  · intro hx'
    have h1 := aux_unit_le hx hx'
    have := h.le _ aux_format_unit
    rw [abs_of_nonpos (by linarith : (2 : ℚ) ^ emin - x ≤ 0)] at this
    linarith [neg_abs_le (r - x), two_zpow_pos emin]

/-- The nearest double. -/
private theorem aux_nearest (q : ℚ) : IsNearest 53 (-1074) q (nearestDyadic q).toRat :=
  nearestAt_isNearest (by norm_num) q

/-- The next double above: above `x`, and below every other above `x`. -/
private theorem aux_nextUp {x : Dyadic 53} (hx : IsFormat 53 (-1074) x.toRat) : -- --- CONCL ---
    IsFormat 53 (-1074) (nextUpNear x).toRat ∧ x.toRat < (nextUpNear x).toRat ∧
      ∀ y, IsFormat 53 (-1074) y → x.toRat < y → (nextUpNear x).toRat ≤ y := by -- --- PROOF ---
  obtain ⟨h1, h2, h3⟩ := ceilAt_isLeastAbove (p := 53) (emin := -1074) (by norm_num)
    (x.toRat + 2 ^ (-1075 : ℤ))
  have hu := two_zpow_pos (-1075)
  refine ⟨h1, by unfold nextUpNear; linarith, fun y hy hxy => h3 y hy ?_⟩
  have h4 := aux_unit_le (IsUnitMultiple.sub (IsFormat.isUnitMultiple hy) (IsFormat.isUnitMultiple
      hx)) (by linarith)
  have h5 : (2 : ℚ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  linarith

/-- A rounded result moved up where the exact one is above it is the least double above. -/
private theorem aux_step {x err : ℚ} {r : Dyadic 53} (h : IsNearest 53 (-1074) x r.toRat)
    (he : 0 < err ↔ r.toRat < x) : -- --- CONCL ---
    IsLeastAbove 53 (-1074) x (stepUpNear r err).toRat := by -- --- PROOF ---
  unfold stepUpNear
  split_ifs with hp
  · have hr := he.mp hp
    obtain ⟨h1, h2, h3⟩ := aux_nextUp h.format
    refine ⟨h1, ?_, fun y hy hxy => h3 y hy (hr.trans_le hxy)⟩
    by_contra hn
    push Not at hn
    have := h.le _ h1
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
    linarith
  · have hr : x ≤ r.toRat := by
      by_contra hn
      exact hp (he.mpr (not_le.mp hn))
    refine ⟨h.format, hr, fun y hy hxy => ?_⟩
    have := h.le y hy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
    linarith

/-- A product of two doubles of at least `2 ^ (l + 106)` is a multiple of `2 ^ l`. -/
private theorem aux_product {x y : ℚ} (hx : IsFormat 53 (-1074) x) (hy : IsFormat 53 (-1074) y)
    {l : ℤ}
    (h : 2 ^ (l + 106) ≤ |x * y|) : -- --- CONCL ---
    IsUnitMultiple l (x * y) := by -- --- PROOF ---
  obtain ⟨m, e, -, hm, rfl⟩ := hx
  obtain ⟨n, f, -, hn, rfl⟩ := hy
  have hm' : |(m : ℚ)| ≤ 2 ^ 53 := by exact_mod_cast hm
  have hn' : |(n : ℚ)| ≤ 2 ^ 53 := by exact_mod_cast hn
  have hef := two_zpow_pos (e + f)
  have he : (m : ℚ) * 2 ^ e * (n * 2 ^ f) = ((m * n : ℤ) : ℚ) * 2 ^ (e + f) := by
    rw [zpow_add₀ two_ne_zero]
    push_cast
    ring
  rw [he] at h ⊢
  refine IsUnitMultiple.mono ?_ ⟨_, rfl⟩
  -- else the product were smaller
  by_contra hlt
  push Not at hlt
  have h1 : |((m * n : ℤ) : ℚ)| ≤ 2 ^ (106 : ℤ) := by
    push_cast
    rw [abs_mul]
    refine (mul_le_mul hm' hn' (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    norm_num
  rw [abs_mul, abs_of_pos hef, zpow_add₀ two_ne_zero, mul_comm] at h
  have h2 : (2 : ℚ) ^ (e + f) < 2 ^ l := zpow_lt_zpow_right₀ one_lt_two hlt
  have h3 := two_zpow_pos 106
  nlinarith [mul_le_mul_of_nonneg_right h1 hef.le]

/-- A rounded number is at most twice the exact one. -/
private theorem aux_near_le {x r : ℚ} (h : IsNearest p emin x r) : |r| ≤ 2 * |x| := by
  have h1 := h.le 0 isFormat_zero
  rw [zero_sub, abs_neg] at h1
  have := abs_sub_abs_le_abs_sub r x
  linarith

/-- `x` lies at or below the next double above its rounding. -/
private theorem aux_le_nextUp {x : ℚ} {r : Dyadic 53} (h : IsNearest 53
    (-1074) x r.toRat) : -- --- CONCL ---
    x ≤ (nextUpNear r).toRat := by -- --- PROOF ---
  obtain ⟨h1, h2, -⟩ := aux_nextUp h.format
  by_contra hn
  push Not at hn
  have := h.le _ h1
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
  linarith

/-- The next double below a rounding is at most the number. -/
private theorem aux_nextDown_le {x : ℚ} {r : Dyadic 53} (h : IsNearest 53 (-1074) x r.toRat) :
    (nextDownNear r).toRat ≤ x := by
  have := aux_le_nextUp (x := -x) (r := r.neg) (by rw [aux_toRat_neg]; exact h.neg)
  rw [nextDownNear, aux_toRat_neg]
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

/-- `add_up` is the least double at or above the sum. -/
theorem addUpNear_isLeastAbove {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) :
    IsLeastAbove 53 (-1074) (a.toRat + b.toRat) (addUpNear a b).toRat := by
  refine aux_step (aux_nearest _) ?_
  beta_reduce
  rw [twoSum_exact (by norm_num) ha hb (aux_nearest _) (aux_nearest _) (aux_nearest _)
    (aux_nearest _) (aux_nearest _) (aux_nearest _), sub_pos]

/-- `add_down` is the greatest double at or below the sum. -/
theorem addDownNear_isGreatestBelow {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) : -- --- CONCL ---
    IsGreatestBelow 53 (-1074) (a.toRat + b.toRat) (addDownNear a b).toRat := by -- --- PROOF ---
  have := (addUpNear_isLeastAbove (a := a.neg) (b := b.neg)
    (by rw [aux_toRat_neg]; exact IsFormat.neg ha)
    (by rw [aux_toRat_neg]; exact IsFormat.neg hb)).neg
  rw [show -(a.neg.toRat + b.neg.toRat) = a.toRat + b.toRat by
    rw [aux_toRat_neg, aux_toRat_neg]; ring] at this
  rwa [addDownNear, aux_toRat_neg]

/-- `sub_up` is the least double at or above the difference. -/
theorem subUpNear_isLeastAbove {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) :
    IsLeastAbove 53 (-1074) (a.toRat - b.toRat) (subUpNear a b).toRat := by
  have := addUpNear_isLeastAbove (b := b.neg) ha
    (by rw [aux_toRat_neg]; exact IsFormat.neg hb)
  rwa [aux_toRat_neg, ← sub_eq_add_neg] at this

/-- `sub_down` is the greatest double at or below the difference. -/
theorem subDownNear_isGreatestBelow {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) :
    IsGreatestBelow 53 (-1074) (a.toRat - b.toRat) (subDownNear a b).toRat := by
  have := (addUpNear_isLeastAbove (a := a.neg)
    (by rw [aux_toRat_neg]; exact IsFormat.neg ha) hb).neg
  rw [show -(a.neg.toRat + b.toRat) = a.toRat - b.toRat by rw [aux_toRat_neg]; ring] at this
  rwa [subDownNear, aux_toRat_neg]

/-- `mul_up` is the least double at or above the product. -/
theorem mulUpNear_isLeastAbove {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) : -- --- CONCL ---
    IsLeastAbove 53 (-1074) (a.toRat * b.toRat) (mulUpNear a b).toRat := by -- --- PROOF ---
  have hP := aux_nearest (a.toRat * b.toRat)
  have hpm := IsFormat.isUnitMultiple hP.format
  have h2 := aux_near_le hP
  unfold mulUpNear
  dsimp only
  set x := a.toRat
  set y := b.toRat
  set P := nearestDyadic (x * y)
  -- the error scaled, for the two orders of the factors
  have hsc₃ : ∀ {u v : ℚ}, u * v = x * y → P.toRat ≠ 0 → IsLeastAbove 53 (-1074) (x * y)
      (stepUpNear P (nearestDyadic (u * 2 ^ 600 * v - P.toRat * 2 ^ 600)).toRat).toRat := by
    intro u v huv h0
    refine aux_step hP ?_
    have hsc : u * 2 ^ 600 * v - P.toRat * 2 ^ 600 = (x * y - P.toRat) * 2 ^ (600 : ℤ) := by
      norm_cast
      rw [← huv]
      ring
    rw [hsc, aux_near_pos (aux_nearest _) ?_]
    · rw [mul_pos_iff_of_pos_right (two_zpow_pos 600), sub_pos]
    have h3 : (2 : ℚ) ^ (-1074 : ℤ) ≤ |P.toRat| := by
      rcases abs_cases P.toRat with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact aux_unit_le hpm (lt_of_le_of_ne (h' ▸ abs_nonneg _) (Ne.symm h0))
      · exact aux_unit_le (IsUnitMultiple.neg hpm)
          (lt_of_le_of_ne (h' ▸ abs_nonneg _) (by simpa using h0))
    -- so the exact product is no multiple of a unit below `2 ^ -1181`
    have h4 : IsUnitMultiple (-1181) (x * y) := by
      refine aux_product ha hb ?_
      have : (2 : ℚ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1181 + 106 : ℤ) := by
        rw [show (-1074 : ℤ) = 1 + (-1181 + 106) from rfl, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    obtain ⟨k, hk⟩ := IsUnitMultiple.sub h4 (IsUnitMultiple.mono (by norm_num) hpm)
    refine IsUnitMultiple.mono (e' := -581) (by norm_num) ⟨k, ?_⟩
    rw [hk, mul_assoc, ← zpow_add₀ two_ne_zero]
    norm_num
  split_ifs with h h0 hs
  · -- 1. the error is a multiple of the least unit
    refine aux_step hP ?_
    rw [aux_near_pos (aux_nearest _) (IsUnitMultiple.sub ?_ hpm), sub_pos]
    rcases h with h | h | h
    · push Not at h
      refine IsUnitMultiple.mono (e' := -1007) (by norm_num) (aux_product ha hb ?_)
      have : (2 : ℚ) ^ (-900 : ℤ) = 2 * 2 ^ (-1007 + 106 : ℤ) := by
        rw [show (-900 : ℤ) = 1 + (-1007 + 106) by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    · rw [h, zero_mul]
      exact ⟨0, by rw [Int.cast_zero, zero_mul]⟩
    · rw [h, mul_zero]
      exact ⟨0, by rw [Int.cast_zero, zero_mul]⟩
  · -- 2. a product that vanishes, of two factors of one sign
    push Not at h
    have hpos : 0 < x * y := by
      rcases lt_or_gt_of_ne h.2.1 with hx | hx
      · refine mul_pos_of_neg_of_neg hx (lt_of_le_of_ne ?_ h.2.2)
        by_contra hy
        rw [eq_iff_iff] at hs
        exact absurd (hs.mpr (not_le.mp hy)) (not_lt.mpr hx.le)
      · exact mul_pos hx ((eq_iff_iff.mp hs).mp hx)
    have he : (⟨1, -1074⟩ : Dyadic 53).toRat = 2 ^ (-1074 : ℤ) := by
      rw [Dyadic.toRat, Int.cast_one, one_mul]
    rw [he]
    refine ⟨aux_format_unit, ?_, fun z hz hxz =>
      aux_unit_le (IsFormat.isUnitMultiple hz) (hpos.trans_le hxz)⟩
    by_contra hn
    push Not at hn
    have := hP.le _ aux_format_unit
    rw [h0, zero_sub, abs_neg, abs_of_pos hpos, abs_of_neg (by linarith)] at this
    linarith [two_zpow_pos (-1074)]
  · -- of two signs: `0`
    push Not at h
    have hneg : x * y < 0 := by
      have hxy : (0 < x) ≠ (0 < y) := hs
      rcases lt_or_gt_of_ne h.2.1 with hx | hx <;> rcases lt_or_gt_of_ne h.2.2 with hy | hy
      · exact absurd (by simp [not_lt.mpr hx.le, not_lt.mpr hy.le]) hxy
      · exact mul_neg_of_neg_of_pos hx hy
      · exact mul_neg_of_pos_of_neg hx hy
      · exact absurd (by simp [hx, hy]) hxy
    rw [h0]
    refine ⟨isFormat_zero, hneg.le, fun z hz hxz => ?_⟩
    by_contra hn
    push Not at hn
    have h3 := aux_unit_le (IsUnitMultiple.neg (IsFormat.isUnitMultiple hz)) (by linarith)
    have := hP.le _ (IsFormat.neg aux_format_unit)
    rw [h0, zero_sub, abs_neg, abs_of_neg hneg, abs_of_nonneg (by linarith)] at this
    linarith [two_zpow_pos (-1074)]
  · exact hsc₃ rfl h0
  · exact hsc₃ (mul_comm _ _) h0

/-- `mul_down` is the greatest double at or below the product. -/
theorem mulDownNear_isGreatestBelow {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) :
    IsGreatestBelow 53 (-1074) (a.toRat * b.toRat) (mulDownNear a b).toRat := by
  have := (mulUpNear_isLeastAbove (a := a.neg)
    (by rw [aux_toRat_neg]; exact IsFormat.neg ha) hb).neg
  rw [show -(a.neg.toRat * b.toRat) = a.toRat * b.toRat by rw [aux_toRat_neg]; ring] at this
  rwa [mulDownNear, aux_toRat_neg]

/-- `div_down` is at most the quotient, and the greatest such double unless the dividend is below
`2 ^ -900`. -/
theorem divDownNear_le {a b : Dyadic 53} (ha : IsFormat 53 (-1074) a.toRat)
    (hb : IsFormat 53 (-1074) b.toRat) : -- --- CONCL ---
    ∀ r ∈ divDownNear a b, 0 < b.toRat ∧
      IsFormat 53 (-1074) r.toRat ∧ r.toRat ≤ a.toRat / b.toRat ∧
      (a.toRat = 0 ∨ 2 ^ (-900 : ℤ) ≤ |a.toRat| →
        IsGreatestBelow 53 (-1074) (a.toRat / b.toRat) r.toRat) := by -- --- PROOF ---
  intro r hr
  unfold divDownNear at hr
  dsimp only at hr
  by_cases hb0 : 0 < b.toRat
  swap
  · rw [if_pos hb0] at hr
    cases hr
  rw [if_neg (not_not.mpr hb0)] at hr
  split_ifs at hr with hs
  all_goals
    simp only [Option.mem_def, Option.some.injEq] at hr
    subst hr
  · -- a dividend near the least double: always one double down
    have hq := aux_nearest (a.toRat / b.toRat)
    refine ⟨hb0, ?_, aux_nextDown_le hq, fun h => ?_⟩
    · have hn : IsFormat 53 (-1074) (nearestDyadic (a.toRat / b.toRat)).neg.toRat := by
        rw [aux_toRat_neg]
        exact IsFormat.neg hq.format
      rw [nextDownNear, aux_toRat_neg]
      exact IsFormat.neg (aux_nextUp hn).1
    · exact absurd hs.2 (not_lt.mpr (h.resolve_left hs.1))
  · -- else the residual has the sign of the error
    have hq := aux_nearest (a.toRat / b.toRat)
    set x := a.toRat
    set y := b.toRat
    set q := nearestDyadic (x / y)
    have hm : IsUnitMultiple (-1074) (q.toRat * y - x) := by
      refine IsUnitMultiple.sub ?_ (IsFormat.isUnitMultiple ha)
      by_cases hq0 : q.toRat = 0
      · rw [hq0, zero_mul]
        exact ⟨0, by rw [Int.cast_zero, zero_mul]⟩
      have hx0 : x ≠ 0 := fun h => hq0 (by
        rw [h, zero_div] at hq
        exact hq.eq_self isFormat_zero)
      have hx : (2 : ℚ) ^ (-900 : ℤ) ≤ |x| := by
        by_contra h
        exact hs ⟨hx0, not_le.mp h⟩
      -- the quotient keeps at least half of the exact one
      have hunit : (2 : ℚ) ^ (-1074 : ℤ) ≤ |q.toRat| := by
        have hpm := IsFormat.isUnitMultiple hq.format
        rcases abs_cases q.toRat with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
        · exact aux_unit_le hpm (lt_of_le_of_ne (h' ▸ abs_nonneg _) (Ne.symm hq0))
        · exact aux_unit_le (IsUnitMultiple.neg hpm)
            (lt_of_le_of_ne (h' ▸ abs_nonneg _) (by simpa using hq0))
      -- the rounding error is at most half of it
      have herr : |q.toRat - x / y| ≤ max (|x / y| / 2 ^ 53) (2 ^ (-1075 : ℤ)) :=
        abs_nearestDyadic_sub_le (x / y)
      have hhalf : |x / y| ≤ 2 * |q.toRat| := by
        have h1 := abs_sub_abs_le_abs_sub (x / y) q.toRat
        rw [abs_sub_comm] at h1
        have h3 : (2 : ℚ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
          rw [show (-1074 : ℤ) = 1 + -1075 from rfl, zpow_add₀ two_ne_zero, zpow_one]
        rcases max_choice (|x / y| / 2 ^ 53) ((2 : ℚ) ^ (-1075 : ℤ)) with h2 | h2 <;>
          rw [h2] at herr
        · have h4 : |x / y| / 2 ^ 53 ≤ |x / y| / 2 := by gcongr; norm_num
          linarith
        · rw [h3] at hunit
          generalize (2 : ℚ) ^ (-1075 : ℤ) = u at *
          linarith [abs_nonneg q.toRat]
      -- so the product with the divisor is not small
      refine IsUnitMultiple.mono (e' := -1007) (by norm_num) (aux_product hq.format hb ?_)
      have h5 : |x| ≤ 2 * |q.toRat * y| := by
        rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0] at hhalf
        rw [abs_mul, abs_of_pos hb0]
        linarith
      have : (2 : ℚ) ^ (-900 : ℤ) = 2 * 2 ^ (-1007 + 106 : ℤ) := by
        rw [show (-900 : ℤ) = 1 + (-1007 + 106) by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      linarith
    have key := (aux_step (x := -(x / y)) (r := q.neg)
      (err := (nearestDyadic (q.toRat * y - x)).toRat) (by rw [aux_toRat_neg]; exact hq.neg) (by
        rw [aux_near_pos (aux_nearest _) hm, sub_pos, aux_toRat_neg, neg_lt_neg_iff,
          div_lt_iff₀ hb0])).neg
    rw [neg_neg, ← aux_toRat_neg] at key
    exact ⟨hb0, key.1, key.2.1, fun _ => key⟩

/-- `widen` holds what lies between two numbers whose nearest doubles are the ends. -/
theorem widenNear_outer {I : Dyadic 53 × Dyadic 53} {u v x : ℚ}
    (hu : IsNearest 53 (-1074) u I.1.toRat) (hv : IsNearest 53 (-1074) v I.2.toRat)
    (hx : u ≤ x ∧ x ≤ v) : (widenNear I).1.toRat ≤ x ∧ x ≤ (widenNear I).2.toRat :=
  ⟨(aux_nextDown_le hu).trans hx.1, hx.2.trans (aux_le_nextUp hv)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

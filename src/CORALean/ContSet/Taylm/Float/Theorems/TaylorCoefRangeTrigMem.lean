module

public import CORALean.ContSet.Interval.Float.Theorems.PiRangeMem
public import CORALean.ContSet.Taylm.Float.Definitions.Basic
public import CORALean.ContSet.Taylm.Float.Operations.TaylorCoefRange

@[expose] public section

/-!
# The range of sine and cosine by their peaks

CORA.cpp's `trig_over_peaks` (`trig_peaks.cpp`): over an interval the sine lies between its smaller
and its larger value at the ends, `-1` where a minimum `-π/2 + 2π m` may lie inside and `1` where a
maximum `π/2 + 2π m` may; the cosine is the sine a quarter later. The peaks are found by the
integers between two quotients by `2π`, each taken outward over the enclosure of `π`.

## Inputs
* `p` – tuning parameter of the scalar's `sin` and `cos`
* `cosine` – the cosine, else the sine
* `a` – the interval
* `x` – point

## Hypotheses
* `hx` – `x` lies in the interval

## Conclusion
* the function's value at `x` lies in the range
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- No maximum inside. -/
private theorem Taylm.aux_sin_le_max {A B y : ℝ} (h1 : A ≤ y) (h2 : y ≤ B)
    (hn : ∀ m : ℤ, ¬ (A ≤ Real.pi / 2 + m * (2 * Real.pi) ∧ Real.pi / 2 + m * (2 * Real.pi) ≤
        B)) : -- --- CONCL ---
    Real.sin y ≤ max (Real.sin A) (Real.sin B) := by -- --- PROOF ---
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Set.Icc A B) ⟨y, h1, h2⟩
    Real.continuous_sin.continuousOn
  have hzy : Real.sin y ≤ Real.sin z := hmax ⟨h1, h2⟩
  have hA : A < z := lt_of_le_of_ne hz.1 fun e => by
    rw [← e] at hzy; exact absurd (hlt.trans_le hzy) (not_lt.mpr (le_max_left _ _))
  have hB : z < B := lt_of_le_of_ne hz.2 fun e => by
    rw [e] at hzy; exact absurd (hlt.trans_le hzy) (not_lt.mpr (le_max_right _ _))
  -- the largest value is inside, so the cosine vanishes there
  have hc : Real.cos z = 0 := by
    have := (hmax.isLocalMax (Icc_mem_nhds hA hB)).hasDerivAt_eq_zero (Real.hasDerivAt_sin z)
    exact this
  have hs : Real.sin z = 1 ∨ Real.sin z = -1 := by
    have := Real.sin_sq_add_cos_sq z
    rw [hc] at this
    exact sq_eq_one_iff.mp (by linarith)
  rcases hs with hs | hs
  · obtain ⟨m, hm⟩ := Real.sin_eq_one_iff.mp hs
    exact hn m ⟨by rw [hm]; exact hz.1, by rw [hm]; exact hz.2⟩
  · linarith [Real.neg_one_le_sin A, le_max_left (Real.sin A) (Real.sin B)]

/-- No minimum inside. -/
private theorem Taylm.aux_min_le_sin {A B y : ℝ} (h1 : A ≤ y) (h2 : y ≤ B)
    (hn : ∀ m : ℤ, ¬ (A ≤ -(Real.pi / 2) + m * (2 * Real.pi) ∧ -(Real.pi / 2) + m * (2 * Real.pi)
        ≤ B)) :
    min (Real.sin A) (Real.sin B) ≤ Real.sin y := by
  have := Taylm.aux_sin_le_max (neg_le_neg h2) (neg_le_neg h1) fun m hm => by
    refine hn (-m) ⟨?_, ?_⟩ <;> push_cast <;> linarith [hm.1, hm.2]
  rw [Real.sin_neg, Real.sin_neg, Real.sin_neg, max_neg_neg, neg_le_neg_iff, min_comm] at this
  exact this

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

omit [ToRat 𝕋] in
/-- A larger divisor of a number at most zero gives more. -/
private theorem Taylm.aux_div_le {a b c : ℝ} (ha : a ≤ 0) (hc : 0 < c) (h : c ≤ b) :
    a / c ≤ a / b := by
  rw [div_le_div_iff₀ hc (hc.trans_le h)]
  nlinarith

omit [ToRat 𝕋] in
/-- The ends of a range of `sin` or `cos`. -/
private theorem Taylm.aux_inRange_peaks {B T : Bool} {lower upper : 𝕋} {y : ℝ} (h1 : -1 ≤ y)
    (h2 : y ≤ 1)
    (hB : B = false → toReal lower ≤ y) (hT : T = false → y ≤ toReal upper) : -- --- CONCL ---
    Taylm.IsInRange ⟨if B then neg one else lower, if T then one else addUp upper zero⟩
        y := by -- --- PROOF ---
  constructor
  · cases B
    · exact hB rfl
    · simpa [toReal_neg, toReal_one] using h1
  · cases T
    · refine (hT rfl).trans (le_trans ?_ (add_le_addUp _ _))
      rw [toReal_zero, add_zero]
    · simpa [toReal_one] using h2

/-- A point `o + 2π m` between the ends is found. -/
private theorem Taylm.aux_hasPeak_of {l h : 𝕋} {off : Interval 𝕋} {o : ℝ} (ho : Taylm.IsInRange off
    o) {m : ℤ}
    (h1 : toReal l ≤ o + m * (2 * Real.pi)) (h2 : o + m *
    (2 * Real.pi) ≤ toReal h) : -- --- CONCL ---
    Taylm.step_hasPeak l h off = true := by -- --- PROOF ---
  have hπ := Interval.piRange_mem (𝕋 := 𝕋)
  set π' := Interval.piRange (𝕋 := 𝕋) with hπ'
  unfold Taylm.step_hasPeak
  simp only [← hπ']
  split_ifs with hP
  · have hP := toReal_lt_of_ltStrict hP
    rw [toReal_zero] at hP
    have q1 : toReal (addDown π'.inf π'.inf) ≤ 2 * Real.pi := by
      linarith [addDown_le_add π'.inf π'.inf, hπ.1]
    have q2 : 2 * Real.pi ≤ toReal (addUp π'.sup π'.sup) := by
      linarith [add_le_addUp π'.sup π'.sup, hπ.2]
    have pp : (0 : ℝ) < 2 * Real.pi := by positivity
    have hs := pp.trans_le q2
    have ha : toReal (subDown l off.sup) ≤ m * (2 * Real.pi) := by
      linarith [subDown_le_sub l off.sup, ho.2]
    have hb : m * (2 * Real.pi) ≤ toReal (subUp h off.inf) := by
      linarith [sub_le_subUp h off.inf, ho.1]
    -- `m` lies between the two quotients
    have c1 : ((ToRat.toRat (minimum (divDown (subDown l off.sup) (addUp π'.sup π'.sup))
        (divDown (subDown l off.sup) (addDown π'.inf π'.inf))) : ℚ) : ℝ) ≤ m := by
      rw [ToRat.toReal_toRat, toReal_minimum]
      have hm : toReal (subDown l off.sup) / (2 * Real.pi) ≤ m := (div_le_iff₀ pp).mpr ha
      rcases le_total 0 (toReal (subDown l off.sup)) with h0 | h0
      · refine min_le_of_left_le ((divDown_le_div _ _ hs).trans (le_trans ?_ hm))
        exact div_le_div_of_nonneg_left h0 pp q2
      · refine min_le_of_right_le ((divDown_le_div _ _ hP).trans (le_trans ?_ hm))
        exact Taylm.aux_div_le h0 hP q1
    -- and below the upper one
    have c2 : (m : ℝ) ≤ ((ToRat.toRat (maximum (divUp (subUp h off.inf) (addUp π'.sup π'.sup))
        (divUp (subUp h off.inf) (addDown π'.inf π'.inf))) : ℚ) : ℝ) := by
      rw [ToRat.toReal_toRat, toReal_maximum]
      have hm : (m : ℝ) ≤ toReal (subUp h off.inf) / (2 * Real.pi) := (le_div_iff₀ pp).mpr hb
      rcases le_total 0 (toReal (subUp h off.inf)) with h0 | h0
      · refine le_max_of_le_right (hm.trans (le_trans ?_ (div_le_divUp _ _ hP)))
        exact div_le_div_of_nonneg_left h0 hP q1
      · refine le_max_of_le_left (hm.trans (le_trans ?_ (div_le_divUp _ _ hs)))
        exact Taylm.aux_div_le h0 pp q2
    rw [decide_eq_true_eq]
    exact (Int.ceil_le.mpr (by exact_mod_cast c1)).trans (Int.le_floor.mpr (by exact_mod_cast c2))
  · rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.rangeTrig_mem (p : ℕ) (cosine : Bool) {a : Interval 𝕋} {x : ℝ}
    (hx : Taylm.IsInRange a x) : -- --- CONCL ---
    Taylm.IsInRange (Taylm.step_rangeTrig p cosine a) (if cosine then Real.cos x else Real.sin
        x) := by -- --- PROOF ---
  have hπ := Interval.piRange_mem (𝕋 := 𝕋)
  set π' := Interval.piRange (𝕋 := 𝕋) with hπ'
  have hq : Taylm.IsInRange (⟨half π'.inf, half π'.sup⟩ : Interval 𝕋) (Real.pi / 2) := by
    simp only [Taylm.IsInRange, toReal_half]; constructor <;> linarith [hπ.1, hπ.2]
  have hqn : Taylm.IsInRange (⟨neg (half π'.sup), neg (half π'.inf)⟩ : Interval 𝕋)
      (-(Real.pi / 2)) := by
    simp only [Taylm.IsInRange, toReal_neg]
    exact ⟨neg_le_neg hq.2, neg_le_neg hq.1⟩
  set φ : ℝ := if cosine then Real.pi / 2 else 0 with hφ
  have hph : Taylm.IsInRange (if cosine then ⟨half π'.inf, half π'.sup⟩ else ⟨zero, zero⟩ : Interval
      𝕋)
      φ := by
    cases cosine
    · exact ⟨toReal_zero.le, toReal_zero.ge⟩
    · exact hq
  -- the cosine is a sine a quarter later
  have hs : ∀ y : ℝ, (if cosine then Real.cos y else Real.sin y) = Real.sin (y + φ) := fun y => by
    cases cosine
    · simp [hφ]
    · simp [hφ, Real.sin_add_pi_div_two]
  have A1 := (addDown_le_add a.inf _).trans (add_le_add le_rfl hph.1)
  have B1 := (add_le_add le_rfl hph.2).trans (add_le_addUp a.sup _)
  have y1 : toReal a.inf + φ ≤ x + φ := by linarith [hx.1]
  have y2 : x + φ ≤ toReal a.sup + φ := by linarith [hx.2]
  unfold Taylm.step_rangeTrig
  simp only [← hπ']
  -- without a peak the ends bound the range
  have hr : -1 ≤ Real.sin (x + φ) ∧ Real.sin (x + φ) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  rw [← hs] at hr
  refine Taylm.aux_inRange_peaks hr.1 hr.2 (fun hb => ?_) fun hb => ?_
  · have := Taylm.aux_min_le_sin y1 y2 fun m hm => by
      rw [Bool.or_eq_false_iff] at hb
      exact absurd (Taylm.aux_hasPeak_of hqn (A1.trans hm.1) (hm.2.trans B1))
        (by rw [hb.2]; simp)
    rw [← hs, ← hs, ← hs] at this
    refine le_trans ?_ this
    cases cosine
    · simpa [toReal_minimum] using min_le_min (sinDown_le p a.inf) (sinDown_le p a.sup)
    · simpa [toReal_minimum] using min_le_min (cosDown_le p a.inf) (cosDown_le p a.sup)
  -- above, by the larger end
  · have := Taylm.aux_sin_le_max y1 y2 fun m hm => by
      rw [Bool.or_eq_false_iff] at hb
      exact absurd (Taylm.aux_hasPeak_of hq (A1.trans hm.1) (hm.2.trans B1)) (by rw [hb.2]; simp)
    rw [← hs, ← hs, ← hs] at this
    refine this.trans ?_
    cases cosine
    · simpa [toReal_maximum] using max_le_max (le_sinUp p a.inf) (le_sinUp p a.sup)
    · simpa [toReal_maximum] using max_le_max (le_cosUp p a.inf) (le_cosUp p a.sup)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

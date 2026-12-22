module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.SinCos
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# The range of sine and cosine over a float range

`cosRange n l u` and `sinRange n l u` enclose `cos x` and `sin x` for every `x ∈ [l, u]`. CORA's
`@interval/cos` locates the extremal points `kπ` by reducing the range modulo `2π`, which needs an
enclosure of `π` and a rounding to an integer, neither of which `FloatOps` has. These certify
monotonicity instead: the derivative on `[l, u]` is within `r` of its value at a float `m` near the
middle, `r ≥ |x - m|`. If it is certified of one sign the function is monotone and the range is
between its values at the ends, rounded outward. Otherwise, if the function itself is certified of
one sign, it is on one arch (`archRange`), between the values at the ends or `±1`. What is left,
wide or around a zero, is the midpoint form `f(m) ± r`, clamped to `[-1, 1]`.

## Inputs
* `n` – number of halvings
* `l` – lower end of the range
* `u` – upper end of the range
* `x` – real point

## Hypotheses
* `h1` – the point is at least the lower end
* `h2` – the point is at most the upper end

## Conclusion
* the cosine of the point lies in the computed enclosure
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       02-October-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace TrigRange

/-- A float near the middle of `[l, u]`; any float would be sound. -/
def midOf (l u : 𝕋) : 𝕋 := half (addUp l u)

/-- At least the distance from `midOf l u` to any point of `[l, u]`. -/
def radOf (l u : 𝕋) : 𝕋 := maximum (subUp u (midOf l u)) (subUp (midOf l u) l)

/-- The range of a function between `lo` and `hi` that solves `g'' = -g`, `L` and `U` its values at
the ends: of one sign it is on one arch, and the flags say that the derivative is certified `≤ 0` or
`≥ 0` at the left or the right end; else it is `[lo, hi]`, clamped. -/
def archRange (lo hi : 𝕋) (L U : Interval 𝕋) (fallL riseU riseL fallU : Bool) : Interval 𝕋 :=
  if le zero lo = true then
    -- above zero: concave, the derivative falls
    if fallL then ⟨U.inf, L.sup⟩ else if riseU then ⟨L.inf, U.sup⟩
    else ⟨minimum L.inf U.inf, one⟩
  else if le hi zero = true then
    -- below zero: convex, the derivative rises
    if riseL then ⟨L.inf, U.sup⟩ else if fallU then ⟨U.inf, L.sup⟩
    else ⟨neg one, maximum L.sup U.sup⟩
  else ⟨maximum (neg one) lo, minimum one hi⟩

end TrigRange

open TrigRange

/-- `cos` over `[l, u]`: falling where the sine is certified non-negative, rising where it is
certified non-positive, an arch or the midpoint form otherwise. -/
def cosRange (n : ℕ) (l u : 𝕋) : Interval 𝕋 :=
  let m := midOf l u
  let r := radOf l u
  if le zero (subDown (sinDown n m) r) = true then ⟨cosDown n u, cosUp n l⟩
  else if le (addUp (sinUp n m) r) zero = true then ⟨cosDown n l, cosUp n u⟩
  else archRange (subDown (cosDown n m) r) (addUp (cosUp n m) r) ⟨cosDown n l, cosUp n l⟩
    ⟨cosDown n u, cosUp n u⟩ (le zero (sinDown n l)) (le (sinUp n u) zero) (le (sinUp n l) zero)
    (le zero (sinDown n u))

/-- `sin` over `[l, u]`: rising where the cosine is certified non-negative, falling where it is
certified non-positive, an arch or the midpoint form otherwise. -/
def sinRange (n : ℕ) (l u : 𝕋) : Interval 𝕋 :=
  let m := midOf l u
  let r := radOf l u
  if le zero (subDown (cosDown n m) r) = true then ⟨sinDown n l, sinUp n u⟩
  else if le (addUp (cosUp n m) r) zero = true then ⟨sinDown n u, sinUp n l⟩
  else archRange (subDown (sinDown n m) r) (addUp (sinUp n m) r) ⟨sinDown n l, sinUp n l⟩
    ⟨sinDown n u, sinUp n u⟩ (le (cosUp n l) zero) (le zero (cosDown n u)) (le zero (cosDown n l))
    (le (cosUp n u) zero)

open SoundFloatArithmetic

variable [SoundFloatArithmetic 𝕋]

private theorem abs_sub_mid_le {l u : 𝕋} {x : ℝ} (h1 : toReal l ≤ x)
    (h2 : x ≤ toReal u) : -- --- CONCL ---
    |x - toReal (midOf l u)| ≤ toReal (radOf l u) := by -- --- PROOF ---
  have hu := sub_le_subUp u (midOf l u)
  have hl := sub_le_subUp (midOf l u) l
  rw [radOf, toReal_maximum, abs_le]
  constructor
  · linarith [le_max_right (toReal (subUp u (midOf l u))) (toReal (subUp (midOf l u) l))]
  · linarith [le_max_left (toReal (subUp u (midOf l u))) (toReal (subUp (midOf l u) l))]

/-- A lower bound on `g` at the middle, less the radius, bounds a 1-Lipschitz `g` on the range. -/
private theorem lip_lower {g : ℝ → ℝ} (hg : ∀ x y, |g x - g y| ≤ |x - y|) {l u : 𝕋} {b : 𝕋}
    (hb : toReal b ≤ g (toReal (midOf l u))) {x : ℝ} (h1 : toReal l ≤ x)
    (h2 : x ≤ toReal u) : -- --- CONCL ---
    toReal (subDown b (radOf l u)) ≤ g x := by -- --- PROOF ---
  have hr := abs_sub_mid_le h1 h2
  have hgx := hg x (toReal (midOf l u))
  have hs := subDown_le_sub b (radOf l u)
  rw [abs_le] at hgx
  linarith [hgx.1]

private theorem lip_upper {g : ℝ → ℝ} (hg : ∀ x y, |g x - g y| ≤ |x - y|) {l u : 𝕋} {b : 𝕋}
    (hb : g (toReal (midOf l u)) ≤ toReal b) {x : ℝ} (h1 : toReal l ≤ x)
    (h2 : x ≤ toReal u) : -- --- CONCL ---
    g x ≤ toReal (addUp b (radOf l u)) := by -- --- PROOF ---
  have hr := abs_sub_mid_le h1 h2
  have hgx := hg x (toReal (midOf l u))
  have hs := add_le_addUp b (radOf l u)
  rw [abs_le] at hgx
  linarith [hgx.2]

private theorem antitoneOn_of_nonneg {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, HasDerivAt f (-f' x) x) {a b : ℝ}
    (h : ∀ x, a ≤ x → x ≤ b → 0 ≤ f' x) : -- --- CONCL ---
    AntitoneOn f (Set.Icc a b) := by -- --- PROOF ---
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hf.continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  linarith [h x hx.1.le hx.2.le]

private theorem monotoneOn_of_nonneg {f f' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x) {a b : ℝ}
    (h : ∀ x, a ≤ x → x ≤ b → 0 ≤ f' x) : -- --- CONCL ---
    MonotoneOn f (Set.Icc a b) := by -- --- PROOF ---
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  exact h x hx.1.le hx.2.le

/-- On an arch above zero, where the derivative `g'` falls, `g` falls behind a point with `g' ≤ 0`,
rises before one with `g' ≥ 0`, and is at least its smaller end value. -/
private theorem arch_bounds {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hd' : ∀ x, HasDerivAt g' (-g x) x) {a b : ℝ} (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) {x : ℝ}
    (h1 : a ≤ x) (h2 : x ≤ b) : -- --- CONCL ---
    (g' a ≤ 0 → g b ≤ g x ∧ g x ≤ g a) ∧ (0 ≤ g' b → g a ≤ g x ∧ g x ≤ g b) ∧
      min (g a) (g b) ≤ g x := by -- --- PROOF ---
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hg' : Continuous g' := continuous_iff_continuousAt.mpr fun z => (hd' z).continuousAt
  have hanti : AntitoneOn g' (Set.Icc a b) := antitoneOn_of_nonneg hg' hd' h0
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, h1.trans h2⟩
  have hb : b ∈ Set.Icc a b := ⟨h1.trans h2, le_rfl⟩
  have hx : x ∈ Set.Icc a b := ⟨h1, h2⟩
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · -- the derivative stays below zero
    have hf := antitoneOn_of_nonneg (f' := fun z => -g' z) hg (fun z => by
      rw [neg_neg]; exact hd z) (a := a) (b := b) fun z hz1 hz2 => by
        linarith [hanti ha ⟨hz1, hz2⟩ hz1]
    exact ⟨hf hx hb h2, hf ha hx h1⟩
  · -- the derivative was above zero before
    have hf := monotoneOn_of_nonneg hg hd (a := a) (b := b) fun z hz1 hz2 =>
      h.trans (hanti ⟨hz1, hz2⟩ hb hz2)
    exact ⟨hf ha hx h1, hf hx hb h2⟩
  · -- before a point with `g' ≥ 0` it has risen, behind one with `g' ≤ 0` it falls
    rcases le_total 0 (g' x) with h | h
    · exact (min_le_left _ _).trans (monotoneOn_of_nonneg hg hd (a := a) (b := x)
        (fun z hz1 hz2 => h.trans (hanti ⟨hz1, hz2.trans h2⟩ hx hz2)) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1)
    · exact (min_le_right _ _).trans (antitoneOn_of_nonneg (f' := fun z => -g' z) hg (fun z => by
        rw [neg_neg]; exact hd z) (a := x) (b := b) (fun z hz1 hz2 => by
          linarith [hanti hx ⟨h1.trans hz1, hz2⟩ hz1]) ⟨le_rfl, h2⟩ ⟨h2, le_rfl⟩ h2)

/-- `archRange` contains `g x` when its flags and bounds are certified. -/
private theorem archRange_mem {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hd' : ∀ x, HasDerivAt g' (-g x) x) (hg1 : ∀ x, -1 ≤ g x ∧ g x ≤ 1) {a b : ℝ}
    {lo hi : 𝕋} {L U : Interval 𝕋} {fallL riseU riseL fallU : Bool}
    (hlh : ∀ x, a ≤ x → x ≤ b → toReal lo ≤ g x ∧ g x ≤ toReal hi)
    (hL : toReal L.inf ≤ g a ∧ g a ≤ toReal L.sup) (hU : toReal U.inf ≤ g b ∧ g b ≤ toReal U.sup)
    (h₁ : fallL = true → g' a ≤ 0) (h₂ : riseU = true → 0 ≤ g' b)
    (h₃ : riseL = true → 0 ≤ g' a) (h₄ : fallU = true → g' b ≤ 0) {x : ℝ} (hx1 : a ≤ x)
    (hx2 : x ≤ b) : -- --- CONCL ---
    toReal (archRange lo hi L U fallL riseU riseL fallU).inf ≤ g x ∧
      g x ≤ toReal (archRange lo hi L U fallL riseU riseL fallU).sup := by -- --- PROOF ---
  unfold archRange
  split_ifs with hs c₁ c₂ hc c₃ c₄
  -- above zero
  iterate 3
    have h0 := toReal_le_of_le hs
    rw [toReal_zero] at h0
    obtain ⟨hf, hr, hm⟩ := arch_bounds hd hd' (fun z z1 z2 => h0.trans (hlh z z1 z2).1) hx1 hx2
    first
      | exact ⟨hU.1.trans (hf (h₁ c₁)).1, (hf (h₁ c₁)).2.trans hL.2⟩
      | exact ⟨hL.1.trans (hr (h₂ c₂)).1, (hr (h₂ c₂)).2.trans hU.2⟩
      | exact ⟨by rw [toReal_minimum]; exact (min_le_min hL.1 hU.1).trans hm,
          by rw [toReal_one]; exact (hg1 x).2⟩
  -- below zero, `-g` is above
  iterate 3
    have h0 := toReal_le_of_le hc
    rw [toReal_zero] at h0
    obtain ⟨hf, hr, hm⟩ := arch_bounds (g := fun z => -g z) (g' := fun z => -g' z)
      (fun z => (hd z).neg) (fun z => (hd' z).neg)
      (fun z z1 z2 => neg_nonneg.mpr ((hlh z z1 z2).2.trans h0)) hx1 hx2
    first
      | have h := hf (neg_nonpos.mpr (h₃ c₃))
        exact ⟨hL.1.trans (neg_le_neg_iff.mp h.2), (neg_le_neg_iff.mp h.1).trans hU.2⟩
      | have h := hr (neg_nonneg.mpr (h₄ c₄))
        exact ⟨hU.1.trans (neg_le_neg_iff.mp h.2), (neg_le_neg_iff.mp h.1).trans hL.2⟩
      | refine ⟨by rw [toReal_neg, toReal_one]; exact (hg1 x).1, ?_⟩
        rw [toReal_maximum]
        rw [min_neg_neg] at hm
        exact (neg_le_neg_iff.mp hm).trans (max_le_max hL.2 hU.2)
  -- the midpoint form
  · rw [toReal_maximum, toReal_minimum, toReal_neg, toReal_one]
    exact ⟨max_le (hg1 x).1 (hlh x hx1 hx2).1, le_min (hg1 x).2 (hlh x hx1 hx2).2⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem cosRange_mem (n : ℕ) {l u : 𝕋} {x : ℝ} (h1 : toReal l ≤ x)
    (h2 : x ≤ toReal u) : -- --- CONCL ---
    toReal (cosRange n l u).inf ≤ Real.cos x ∧
      Real.cos x ≤ toReal (cosRange n l u).sup := by -- --- PROOF ---
  have hl : toReal l ≤ toReal u := le_trans h1 h2
  have hlu : toReal l ∈ Set.Icc (toReal l) (toReal u) := ⟨le_rfl, hl⟩
  have huu : toReal u ∈ Set.Icc (toReal l) (toReal u) := ⟨hl, le_rfl⟩
  have hx : x ∈ Set.Icc (toReal l) (toReal u) := ⟨h1, h2⟩
  simp only [cosRange]
  split_ifs with hs hc
  · -- the sine non-negative on the range: the cosine falls
    have hs0 : ∀ z, toReal l ≤ z → z ≤ toReal u → 0 ≤ Real.sin z := fun z hz1 hz2 => by
      have := toReal_le_of_le hs
      rw [toReal_zero] at this
      exact le_trans this (lip_lower Real.abs_sin_sub_sin_le (sinDown_le n _) hz1 hz2)
    have ha := antitoneOn_of_nonneg Real.continuous_cos Real.hasDerivAt_cos hs0
    exact ⟨le_trans (cosDown_le n u) (ha hx huu h2), le_trans (ha hlu hx h1) (le_cosUp n l)⟩
  · -- the sine non-positive on the range: the cosine rises
    have hs0 : ∀ z, toReal l ≤ z → z ≤ toReal u → 0 ≤ -Real.sin z := fun z hz1 hz2 => by
      have := toReal_le_of_le hc
      rw [toReal_zero] at this
      linarith [lip_upper Real.abs_sin_sub_sin_le (le_sinUp n _) hz1 hz2]
    have hd : ∀ z, HasDerivAt Real.cos (-Real.sin z) z := Real.hasDerivAt_cos
    have hm := monotoneOn_of_nonneg Real.continuous_cos hd hs0
    exact ⟨le_trans (cosDown_le n l) (hm hlu hx h1), le_trans (hm hx huu h2) (le_cosUp n u)⟩
  · -- an arch of the cosine, its derivative `-sin`
    refine archRange_mem (g' := fun z => -Real.sin z) Real.hasDerivAt_cos
      (fun z => (Real.hasDerivAt_sin z).neg)
      (fun z => ⟨Real.neg_one_le_cos z, Real.cos_le_one z⟩)
      (fun z z1 z2 => ⟨lip_lower Real.abs_cos_sub_cos_le (cosDown_le n _) z1 z2,
        lip_upper Real.abs_cos_sub_cos_le (le_cosUp n _) z1 z2⟩)
      ⟨cosDown_le n l, le_cosUp n l⟩ ⟨cosDown_le n u, le_cosUp n u⟩ ?_ ?_ ?_ ?_ h1 h2 <;>
      intro h <;> have h := toReal_le_of_le h <;> rw [toReal_zero] at h
    · exact neg_nonpos.mpr (h.trans (sinDown_le n l))
    · exact neg_nonneg.mpr ((le_sinUp n u).trans h)
    · exact neg_nonneg.mpr ((le_sinUp n l).trans h)
    · exact neg_nonpos.mpr (h.trans (sinDown_le n u))

/-- `sinRange` contains `sin x` for every `x` in the float range. -/
theorem sinRange_mem (n : ℕ) {l u : 𝕋} {x : ℝ} (h1 : toReal l ≤ x)
    (h2 : x ≤ toReal u) : -- --- CONCL ---
    toReal (sinRange n l u).inf ≤ Real.sin x ∧
      Real.sin x ≤ toReal (sinRange n l u).sup := by -- --- PROOF ---
  have hl : toReal l ≤ toReal u := le_trans h1 h2
  have hlu : toReal l ∈ Set.Icc (toReal l) (toReal u) := ⟨le_rfl, hl⟩
  have huu : toReal u ∈ Set.Icc (toReal l) (toReal u) := ⟨hl, le_rfl⟩
  have hx : x ∈ Set.Icc (toReal l) (toReal u) := ⟨h1, h2⟩
  simp only [sinRange]
  split_ifs with hs hc
  · -- the cosine non-negative on the range: the sine rises
    have hc0 : ∀ z, toReal l ≤ z → z ≤ toReal u → 0 ≤ Real.cos z := fun z hz1 hz2 => by
      have := toReal_le_of_le hs
      rw [toReal_zero] at this
      exact le_trans this (lip_lower Real.abs_cos_sub_cos_le (cosDown_le n _) hz1 hz2)
    have hm := monotoneOn_of_nonneg Real.continuous_sin Real.hasDerivAt_sin hc0
    exact ⟨le_trans (sinDown_le n l) (hm hlu hx h1), le_trans (hm hx huu h2) (le_sinUp n u)⟩
  · -- the cosine non-positive on the range: the sine falls
    have hc0 : ∀ z, toReal l ≤ z → z ≤ toReal u → 0 ≤ -Real.cos z := fun z hz1 hz2 => by
      have := toReal_le_of_le hc
      rw [toReal_zero] at this
      linarith [lip_upper Real.abs_cos_sub_cos_le (le_cosUp n _) hz1 hz2]
    have hd : ∀ z, HasDerivAt Real.sin (-(-Real.cos z)) z := fun z => by
      rw [neg_neg]; exact Real.hasDerivAt_sin z
    have ha := antitoneOn_of_nonneg Real.continuous_sin hd hc0
    exact ⟨le_trans (sinDown_le n u) (ha hx huu h2), le_trans (ha hlu hx h1) (le_sinUp n l)⟩
  · -- an arch of the sine, its derivative the cosine
    refine archRange_mem (g' := Real.cos) Real.hasDerivAt_sin Real.hasDerivAt_cos
      (fun z => ⟨Real.neg_one_le_sin z, Real.sin_le_one z⟩)
      (fun z z1 z2 => ⟨lip_lower Real.abs_sin_sub_sin_le (sinDown_le n _) z1 z2,
        lip_upper Real.abs_sin_sub_sin_le (le_sinUp n _) z1 z2⟩)
      ⟨sinDown_le n l, le_sinUp n l⟩ ⟨sinDown_le n u, le_sinUp n u⟩ ?_ ?_ ?_ ?_ h1 h2 <;>
      intro h <;> have h := toReal_le_of_le h <;> rw [toReal_zero] at h
    · exact (le_cosUp n l).trans h
    · exact h.trans (cosDown_le n u)
    · exact h.trans (cosDown_le n l)
    · exact (le_cosUp n u).trans h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

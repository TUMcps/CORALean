module

public import CORALean.NN.Layers.Operations.SoftmaxUpperLine
public import CORALean.Global.Float.LogDownPosLe
public import CORALean.NN.Layers.Theorems.Basic

@[expose] public section

/-!
# A softmax's upper line holds

`exp` is convex, so `exp y - c y` is at most its larger value at the ends of `[-log u, -log l]`. The
weights `Wₜ exp d⁰ₜ / S` and `b / S` sum to one, so by Jensen's inequality `s / S` is at least
`exp (∑ₜ wₜ (dₜ - d⁰ₜ))`: `log s` is above its tangent. Every stored term is rounded outward, the
slopes' rounding is paid at the largest arguments, and the margins are not negative.

## Inputs
* `k` – the exponential's reduction depth
* `p` – the logarithm's bisection steps
* `w₁` – the chord's margin factor (CORA.cpp's `16 eps`)
* `w₂` – the tangent's margin factor (CORA.cpp's `4 (n + 4) eps`)
* `W` – the row of weights, not negative
* `b` – the bias, not negative
* `l` – lower bound of the sum
* `u` – upper bound of the sum
* `ld` – lower bounds of the exponentials' arguments
* `ud` – upper bounds of the exponentials' arguments
* `d` – the exponentials' arguments

## Hypotheses
* `hw₁` – the first factor is not negative
* `hw₂` – the second factor is not negative
* `hW` – the weights are not negative
* `hb` – the bias is not negative
* `hld` – the arguments are above their lower bounds
* `hud` – the arguments are below their upper bounds
* `hk` – the upper bounds are within `expUp`'s range
* `hl` – the sum is above its lower bound
* `hu` – the sum is below its upper bound

## Conclusion
* where the line `(o, g, e)` exists, `1 / s`, hence the layer's `1 / max s 1`, is at most
  `o - ∑ₜ g Wₜ eₜ dₜ`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `exp y ≤ a + c y` between two points where it holds. -/
private theorem aux_chord {c a y₁ y₂ y : ℝ} (h₁ : Real.exp y₁ - c * y₁ ≤ a)
    (h₂ : Real.exp y₂ - c * y₂ ≤ a) (hy₁ : y₁ ≤ y) (hy₂ : y ≤ y₂) : -- --- CONCL ---
    Real.exp y ≤ a + c * y := by -- --- PROOF ---
  rcases eq_or_lt_of_le (hy₁.trans hy₂) with he | hlt
  · have : y = y₁ := le_antisymm (he ▸ hy₂) hy₁
    subst this; linarith
  · -- the weights of the two ends
    have hd : 0 < y₂ - y₁ := sub_pos.2 hlt
    have hc := convexOn_exp.2 (Set.mem_univ y₁) (Set.mem_univ y₂)
      (div_nonneg (sub_nonneg.2 hy₂) hd.le) (div_nonneg (sub_nonneg.2 hy₁) hd.le)
      (by field_simp; ring)
    have hy : (y₂ - y) / (y₂ - y₁) * y₁ + (y - y₁) / (y₂ - y₁) * y₂ = y := by field_simp; ring
    simp only [smul_eq_mul, hy] at hc
    have e1 := mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.2 hy₂) hd.le)
    have e2 := mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.2 hy₁) hd.le)
    have hs : (y₂ - y) / (y₂ - y₁) + (y - y₁) / (y₂ - y₁) = 1 := by field_simp; ring
    linear_combination hc + e1 + e2 + c * hy + a * hs

/-- `log ∑ₜ Wₜ exp dₜ + b` is above its tangent at `d⁰`. -/
private theorem aux_tangent {W d d₀ : Fin n → ℝ} {b : ℝ} (hW : ∀ t, 0 ≤ W t) (hb : 0 ≤ b)
    (hS : 0 < ∑ t, W t * Real.exp (d₀ t) + b) : -- --- CONCL ---
    let S := ∑ t, W t * Real.exp (d₀ t) + b
    Real.log S + ∑ t, W t * Real.exp (d₀ t) / S * (d t - d₀ t) ≤
      Real.log (∑ t, W t * Real.exp (d t) + b) := by -- --- PROOF ---
  intro S
  have hSne : S ≠ 0 := hS.ne'
  set m := ∑ t, W t * Real.exp (d₀ t) / S * (d t - d₀ t) with hm
  -- each exponential is above its tangent at the mean `m`
  have hterm : ∀ t, W t * Real.exp (d₀ t) * (Real.exp m * (1 + (d t - d₀ t) - m)) ≤
      W t * Real.exp (d t) := fun t => by
    have h1 := Real.add_one_le_exp (d t - d₀ t - m)
    have h2 : Real.exp (d₀ t) * (Real.exp m * Real.exp (d t - d₀ t - m)) = Real.exp (d t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [← h2, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le) (hW t)
  have hzero : b * (Real.exp m * (1 - m)) ≤ b := by
    have h1 := Real.add_one_le_exp (-m)
    have h2 : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left (show 1 - m ≤ Real.exp (-m) by linarith)
      (Real.exp_pos m).le
    rw [h2] at h3
    exact mul_le_of_le_one_right hb h3
  -- they sum to `S exp m`
  have hsum : S * Real.exp m ≤ ∑ t, W t * Real.exp (d t) + b := by
    have h1 := add_le_add (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t) hzero
    refine le_of_eq_of_le ?_ h1
    have h2 : S * m = ∑ t, W t * Real.exp (d₀ t) * (d t - d₀ t) := by
      rw [hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp
    have h3 : ∑ t, W t * Real.exp (d₀ t) * (Real.exp m * (1 + (d t - d₀ t) - m)) =
        Real.exp m * ((1 - m) * (S - b) + S * m) := by
      rw [h2, show S - b = ∑ t, W t * Real.exp (d₀ t) by simp [S], Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h3]; ring
  have := Real.log_le_log (mul_pos hS (Real.exp_pos m)) hsum
  rwa [Real.log_mul hS.ne' (Real.exp_pos m).ne', Real.log_exp] at this

/-- The chord's offset holds at both ends, and its margin is not negative. -/
private theorem aux_offset (k p : ℕ) {w₁ l u c : 𝕋} (hw₁ : 0 ≤ toReal w₁) (hc : 0 ≤ toReal c)
    (hl : 0 < toReal l) (hu : toReal l ≤ toReal u) {s : ℝ} (hs : toReal l ≤ s)
    (hs' : s ≤ toReal u) : -- --- CONCL ---
    1 / s ≤ toReal (step_softmaxChordOffset k p w₁ l u c) -
      toReal c * Real.log s := by -- --- PROOF ---
  have hs0 := hl.trans_le hs
  have hu0 := hl.trans_le hu
  unfold step_softmaxChordOffset
  dsimp only
  set y₁ := neg (logUp k p u) with hy₁
  set y₂ := neg (logUp k p l) with hy₂
  set M := addUp (divUp one l) (mulUp c (addUp (absolute y₁) (absolute y₂)))
  set e₁ := subUp (divUp one u) (mulDown c y₁) with he₁
  set e₂ := subUp (divUp one l) (mulDown c y₂) with he₂
  -- the margin
  have hM : 0 ≤ toReal (mulUp M w₁) := by
    have h0 := div_le_divUp one l hl
    rw [toReal_one] at h0
    have h0' : 0 < 1 / toReal l := by positivity
    have h1 := add_le_addUp (absolute y₁) (absolute y₂)
    rw [toReal_absolute, toReal_absolute] at h1
    have h2 := mul_le_mulUp c (addUp (absolute y₁) (absolute y₂))
    have h3 : _ ≤ toReal M :=
      add_le_addUp (divUp one l) (mulUp c (addUp (absolute y₁) (absolute y₂)))
    have h4 := mul_nonneg hc ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h1)
    exact (mul_nonneg (by linarith) hw₁).trans (mul_le_mulUp _ _)
  have hA := add_le_addUp (maximum e₁ e₂) (mulUp M w₁)
  rw [toReal_maximum] at hA
  -- an end `v` of the sum's range, at the rounded logarithm
  have hend : ∀ v : 𝕋, 0 < toReal v → Real.exp (-Real.log (toReal v)) -
      toReal c * (-Real.log (toReal v)) ≤
        toReal (subUp (divUp one v) (mulDown c (neg (logUp k p v)))) := by
    intro v hv
    have h1 := div_le_divUp one v hv
    have h2 := mulDown_le_mul c (neg (logUp k p v))
    have h3 := sub_le_subUp (divUp one v) (mulDown c (neg (logUp k p v)))
    have h4 := mul_le_mul_of_nonneg_left (le_logUp k p v hv) hc
    rw [toReal_one, one_div] at h1
    rw [toReal_neg] at h2
    rw [Real.exp_neg, Real.exp_log hv]
    linarith
  have hm₁ := le_max_left (toReal e₁) (toReal e₂)
  have hm₂ := le_max_right (toReal e₁) (toReal e₂)
  have h := aux_chord (a := toReal (addUp (maximum e₁ e₂) (mulUp M w₁)))
    ((hend u hu0).trans (by linarith)) ((hend l hl).trans (by linarith))
    (neg_le_neg (Real.log_le_log hs0 hs')) (neg_le_neg (Real.log_le_log hl hs))
  rw [Real.exp_neg, Real.exp_log hs0] at h
  rw [one_div]
  linarith

/-- The stored shift is above `(∑ₜ Wₜ exp d⁰ₜ d⁰ₜ) / S`. -/
private theorem aux_shift {W eD eU d₀ : Vec 𝕋 n} {sD sU : 𝕋} (hW : ∀ t, 0 ≤ toReal (W t))
    {x : Fin n → ℝ} (hD : ∀ t, toReal (eD t) ≤ x t) (hU : ∀ t, x t ≤ toReal (eU t)) {S : ℝ}
    (h0 : 0 < toReal sD) (hS : toReal sD ≤ S) (hS' : S ≤ toReal sU) : -- --- CONCL ---
    (∑ t, toReal (W t) * (x t * toReal (d₀ t))) / S ≤
      toReal (step_softmaxShift W eD eU d₀ sD sU) := by -- --- PROOF ---
  unfold step_softmaxShift
  dsimp only
  set N := dotUp W fun t => maximum (mulUp (eD t) (d₀ t)) (mulUp (eU t) (d₀ t)) with hN
  have h1 : ∑ t, toReal (W t) * (x t * toReal (d₀ t)) ≤ toReal N := by
    refine le_trans (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hW t))
      (le_dotUp W _)
    rw [toReal_maximum]
    rcases le_total 0 (toReal (d₀ t)) with h | h
    · exact ((mul_le_mul_of_nonneg_right (hU t) h).trans (mul_le_mulUp _ _)).trans
        (le_max_right _ _)
    · exact ((mul_le_mul_of_nonpos_right (hD t) h).trans (mul_le_mulUp _ _)).trans (le_max_left _ _)
  have hS0 := h0.trans_le hS
  rw [toReal_maximum]
  refine (div_le_div_of_nonneg_right h1 hS0.le).trans ?_
  rcases le_total 0 (toReal N) with h | h
  · exact ((div_le_div_of_nonneg_left h h0 hS).trans (div_le_divUp N sD h0)).trans (le_max_left _ _)
  · refine (le_trans ?_ (div_le_divUp N sU (hS0.trans_le hS'))).trans (le_max_right _ _)
    rw [div_le_div_iff₀ hS0 (hS0.trans_le hS')]
    exact mul_le_mul_of_nonpos_left hS' h

/-- The stored slopes are below `c Wₜ exp d⁰ₜ / S`, by at most the stored gap over the arguments. -/
private theorem aux_gap {W eD eU ld ud : Vec 𝕋 n} {c g sD : 𝕋} (hW : ∀ t, 0 ≤ toReal (W t))
    {x d : Fin n → ℝ} (hU : ∀ t, x t ≤ toReal (eU t)) (hx : ∀ t, 0 ≤ x t) {S : ℝ}
    (hD : ∀ t, toReal (eD t) ≤ x t) (hc : 0 ≤ toReal c) (hg0 : 0 ≤ toReal g)
    (hg : toReal g ≤ toReal c / S) (h0 : 0 < toReal sD) (hS : toReal sD ≤ S)
    (hld : ∀ t, toReal (ld t) ≤ d t) (hud : ∀ t, d t ≤ toReal (ud t)) : -- --- CONCL ---
    ∑ t, toReal g * toReal (W t) * toReal (eD t) * d t -
        ∑ t, toReal c * (toReal (W t) * x t / S) * d t ≤
      toReal (step_softmaxGap W eD eU ld ud c g sD) := by -- --- PROOF ---
  unfold step_softmaxGap
  refine le_trans ?_ (le_dotUp W _)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have hS0 := h0.trans_le hS
  -- the two roundings of the slope
  have h1 : toReal (mulDown g (eD t)) ≤ toReal c / S * x t := by
    refine (mulDown_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (hD t) hg0).trans
      (mul_le_mul_of_nonneg_right hg (hx t)))
  have h2 : toReal c / S * x t ≤ toReal (mulUp (divUp c sD) (eU t)) := by
    have h3 := (div_le_div_of_nonneg_left hc h0 hS).trans (div_le_divUp c sD h0)
    exact (mul_le_mul h3 (hU t) (hx t) ((div_nonneg hc hS0.le).trans h3)).trans (mul_le_mulUp _ _)
  have h4 : toReal g * toReal (eD t) ≤ toReal c / S * x t :=
    (mul_le_mul_of_nonneg_left (hD t) hg0).trans (mul_le_mul_of_nonneg_right hg (hx t))
  have h5 := sub_le_subUp (mulUp (divUp c sD) (eU t)) (mulDown g (eD t))
  have h6 := mulDown_le_mul g (eD t)
  have hd : |d t| ≤ toReal (maximum (absolute (ld t)) (absolute (ud t))) := by
    rw [toReal_maximum, toReal_absolute, toReal_absolute]
    exact abs_le_max_abs_abs (hld t) (hud t)
  -- times an argument of at most the stored magnitude
  have h7 : (toReal g * toReal (eD t) - toReal c / S * x t) * d t ≤
      (toReal c / S * x t - toReal g * toReal (eD t)) * |d t| := by
    have := neg_abs_le (d t)
    nlinarith only [this, h4]
  have h8 := mul_le_mul (show toReal c / S * x t - toReal g * toReal (eD t) ≤
      toReal (subUp (mulUp (divUp c sD) (eU t)) (mulDown g (eD t))) by linarith) hd (abs_nonneg _)
      (by linarith)
  have h9 := mul_le_mul_of_nonneg_left ((h7.trans h8).trans (mul_le_mulUp _ _)) (hW t)
  refine le_of_eq_of_le ?_ h9
  ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem softmaxUpperLine_holds (k p : ℕ) {w₁ w₂ : 𝕋} (hw₁ : 0 ≤ toReal w₁) (hw₂ : 0 ≤ toReal w₂)
    {W : Vec 𝕋 n} {b l u : 𝕋} {ld ud : Vec 𝕋 n} (hW : ∀ t, 0 ≤ toReal (W t)) (hb : 0 ≤ toReal b)
    {d : Vec ℝ n} (hld : ∀ t, toReal (ld t) ≤ d t) (hud : ∀ t, d t ≤ toReal (ud t))
    (hk : ∀ t, toReal (ud t) ≤ 2 ^ k / 2)
    (hl : toReal l ≤ ∑ t, toReal (W t) * Real.exp (d t) + toReal b)
    (hu : ∑ t, toReal (W t) * Real.exp (d t) + toReal b ≤ toReal u) : -- --- CONCL ---
    ∀ L ∈ softmaxUpperLine k p w₁ w₂ W b l u ld ud,
      let s := ∑ t, toReal (W t) * Real.exp (d t) + toReal b
      let v := toReal L.1 - ∑ t, toReal L.2.1 * toReal (W t) * toReal (L.2.2 t) * d t
      1 / max s 1 ≤ v ∧ 1 / s ≤ v := by -- --- PROOF ---
  rintro ⟨o, g, e⟩ h s v
  rw [Option.mem_def] at h
  unfold softmaxUpperLine at h
  dsimp only at h
  split_ifs at h with hpos
  rw [Bool.and_eq_true] at hpos
  have hl0 := toReal_lt_of_ltStrict hpos.1
  have hs0 := toReal_lt_of_ltStrict hpos.2
  rw [toReal_zero] at hl0 hs0
  have hsp : 0 < s := hl0.trans_le hl
  suffices hv : 1 / s ≤ v from ⟨(one_div_le_one_div_of_le hsp (le_max_left _ _)).trans hv, hv⟩
  -- the stored pieces
  set d₀ := step_softmaxMiddle ld ud with hd₀
  set u' := maximum u l with hu'
  set c := step_softmaxChord k p w₁ l u' with hcdef
  set a := step_softmaxChordOffset k p w₁ l u' c with hadef
  set sD := addDown (dotDown W fun t => expDown k (d₀ t)) b with hsD
  set sU := addUp (dotUp W fun t => expUp k (d₀ t)) b with hsU
  set S : ℝ := ∑ t, toReal (W t) * Real.exp (toReal (d₀ t)) + toReal b with hS
  have hc : 0 ≤ toReal c := by
    rw [hcdef, step_softmaxChord, toReal_maximum, toReal_zero]; exact le_max_right _ _
  -- the exponentials at the middle, and their sum
  have hmid : ∀ t, toReal (d₀ t) ≤ 2 ^ k / 2 := fun t => by
    have h1 := addDown_le_add (ld t) (ud t)
    have h2 : toReal (d₀ t) = toReal (addDown (ld t) (ud t)) / 2 := by
      rw [hd₀, step_softmaxMiddle, toReal_half]
    linarith [hk t, hld t, hud t]
  have hD : ∀ t, toReal (expDown k (d₀ t)) ≤ Real.exp (toReal (d₀ t)) := fun t => expDown_le k _
  have hU : ∀ t, Real.exp (toReal (d₀ t)) ≤ toReal (expUp k (d₀ t)) :=
    fun t => le_expUp k _ (hmid t)
  have hSD : toReal sD ≤ S := by
    refine (addDown_le_add _ _).trans (add_le_add_left ((dotDown_le _ _).trans
      (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hD t) (hW t))) _)
  have hSU : S ≤ toReal sU := by
    refine le_trans (add_le_add_left ((Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hU t) (hW t)).trans (le_dotUp _ _)) _) (add_le_addUp _ _)
  have hS0 : 0 < S := hs0.trans_le hSD
  -- the chord, then the tangent
  have hlu : toReal l ≤ toReal u' := by rw [hu', toReal_maximum]; exact le_max_right _ _
  have huu : toReal u ≤ toReal u' := by rw [hu', toReal_maximum]; exact le_max_left _ _
  have h1 := aux_offset k p hw₁ hc hl0 hlu hl (hu.trans huu)
  have h2 := aux_tangent (d := d) hW hb hS0
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have h4 := mul_le_mul_of_nonneg_left (aux_shift (d₀ := d₀) hW hD hU hs0 hSD hSU) hc
  have h5 := mul_le_mul_of_nonneg_left ((logDownPos_le k p sD hs0).trans
    (Real.log_le_log hs0 hSD)) hc
  injection h with h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  set y := logDownPos k p sD with hy
  set shift := step_softmaxShift W (fun t => expDown k (d₀ t)) (fun t => expUp k (d₀ t)) d₀ sD sU
    with hshift
  have hgS : toReal (maximum (divDown c sU) zero) ≤ toReal c / S := by
    rw [toReal_maximum, toReal_zero]
    exact max_le ((divDown_le_div c sU (hS0.trans_le hSU)).trans
      (div_le_div_of_nonneg_left hc hS0 hSU)) (div_nonneg hc hS0.le)
  have h6 := aux_gap (g := maximum (divDown c sU) zero) (d := d) (ld := ld) (ud := ud) hW hU
    (fun t => (Real.exp_pos _).le) hD hc
    (by rw [toReal_maximum, toReal_zero]; exact le_max_right _ _) hgS hs0 hSD hld hud
  -- the margin
  set reach := divUp (dotUp W fun t => mulUp (expUp k (d₀ t)) (half (subUp (ud t) (ld t)))) sD
  have hreach : 0 ≤ toReal reach := by
    have hN : 0 ≤ toReal (dotUp W fun t =>
        mulUp (expUp k (d₀ t)) (half (subUp (ud t) (ld t)))) := by
      refine (Finset.sum_nonneg fun t _ => mul_nonneg (hW t) ?_).trans (le_dotUp _ _)
      refine (mul_nonneg ((Real.exp_pos _).le.trans (hU t)) ?_).trans (mul_le_mulUp _ _)
      rw [toReal_half]
      linarith [sub_le_subUp (ud t) (ld t), hld t, hud t]
    exact (div_nonneg hN hs0.le).trans (div_le_divUp _ _ hs0)
  set inner := addUp (addUp (addUp (absolute y) (absolute shift)) reach) one with hinner
  have hin : 0 ≤ toReal inner := by
    have e1 := add_le_addUp (absolute y) (absolute shift)
    have e2 := add_le_addUp (addUp (absolute y) (absolute shift)) reach
    have e3 := add_le_addUp (addUp (addUp (absolute y) (absolute shift)) reach) one
    rw [toReal_absolute, toReal_absolute] at e1
    rw [toReal_one] at e3
    linarith [abs_nonneg (toReal y), abs_nonneg (toReal shift)]
  have hmar : 0 ≤ toReal (mulUp (mulUp c inner) w₂) :=
    (mul_nonneg ((mul_nonneg hc hin).trans (mul_le_mulUp _ _)) hw₂).trans (mul_le_mulUp _ _)
  -- the offset's roundings
  have r1 := subDown_le_sub y shift
  have r2 := (mulDown_le_mul c (subDown y shift)).trans (mul_le_mul_of_nonneg_left r1 hc)
  have r3 := sub_le_subUp a (mulDown c (subDown y shift))
  have r4 := add_le_addUp (subUp a (mulDown c (subDown y shift))) (mulUp (mulUp c inner) w₂)
  have r5 := add_le_addUp (addUp (subUp a (mulDown c (subDown y shift))) (mulUp (mulUp c inner) w₂))
    (step_softmaxGap W (fun t => expDown k (d₀ t)) (fun t => expUp k (d₀ t)) ld ud c
      (maximum (divDown c sU) zero) sD)
  -- the tangent's sum, split at the middle
  have hsplit : toReal c * ∑ t, toReal (W t) * Real.exp (toReal (d₀ t)) / S * (d t - toReal (d₀ t))
      = ∑ t, toReal c * (toReal (W t) * Real.exp (toReal (d₀ t)) / S) * d t -
        toReal c * ((∑ t, toReal (W t) * (Real.exp (toReal (d₀ t)) * toReal (d₀ t))) / S) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [mul_add, hsplit] at h3
  show 1 / s ≤ _ - _
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

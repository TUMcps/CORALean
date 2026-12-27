module

public import CORALean.Global.Float.SqrtDownCoraLe
public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Layers.Operations.SecantLineJacobian
public import CORALean.NN.Layers.Theorems.Real.EqPmArtanhOfSigmoidDeriv
public import CORALean.NN.Layers.Theorems.Real.SigmoidNeg
public import CORALean.NN.Operations.SecantLineJacobianFloat
public import CORALean.NN.Theorems.BracketHoldsQuot
public import CORALean.NN.Theorems.BracketHoldsSign

@[expose] public section

/-!
# The brackets hold the derivatives of the sigmoid's secant line

`secantLineJacobianFloat` holds `secantLineJacobian` of the bounds. The width's bracket above zero
says that the bounds are in order and not equal.

## Inputs
* `k` – the precision of the elementary functions
* `w` – the rounding's share
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* `hlu` – the width is above zero, rounded down too

## Conclusion
* every bracket holds its derivative
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The slope is positive, so `√(1 - 4 m)` is below one, and the clipped points are held. -/
private theorem aux_clippedPoints (k : ℕ) {M : Bracket 𝕋} {m : ℝ} (l u : 𝕋) (hM : M.Holds m)
    (hm : 0 < m) : -- --- CONCL ---
    let X := 2 * Real.artanh (√(1 - 4 * m))
    (step_clippedPoints k M l u).1.Holds (min (max X (toReal l)) (toReal u)) ∧
      (step_clippedPoints k M l u).2.Holds
        (min (max (-X) (toReal l)) (toReal u)) := by -- --- PROOF ---
  intro X
  have hr := (Bracket.holds_one.sub ((hM.add hM).add (hM.add hM))).max Bracket.holds_zero
  unfold step_clippedPoints
  dsimp only
  generalize (Bracket.point one - ((M + M) + (M + M))).max (Bracket.point zero) = r at hr ⊢
  -- the root is the radicand's floored at zero
  have hroot : √(max (1 - (m + m + (m + m))) 0) = √(1 - 4 * m) := by
    rcases le_total (1 - 4 * m) 0 with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right (by linarith), Real.sqrt_zero]
    · rw [max_eq_left (by linarith)]; congr 1; ring
  have hs0 : 0 ≤ √(1 - 4 * m) := Real.sqrt_nonneg _
  have hs1 : √(1 - 4 * m) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hX0 : 0 ≤ X := mul_nonneg zero_le_two (Real.artanh_nonneg hs0)
  obtain ⟨hlo, hhi⟩ := hr
  replace hlo := (sqrtDownCora_le k _).trans (Real.sqrt_le_sqrt hlo)
  replace hhi := (Real.sqrt_le_sqrt hhi).trans (le_sqrtUp k _)
  rw [hroot] at hlo hhi
  have ha := atanhDownCapped_le k _ hlo hs0 hs1
  have haa := addDown_le_add (atanhDownCapped k (sqrtDownCora k r.lo))
    (atanhDownCapped k (sqrtDownCora k r.lo))
  -- both ends, clipped
  split_ifs with hg
  · -- `X` is bounded from above
    have h₁ := toReal_lt_of_ltStrict hg
    have h₂ := subDown_le_sub one (sqrtUp k r.hi)
    rw [toReal_zero] at h₁
    rw [toReal_one] at h₂
    have hb := (Real.artanh_le_artanh (by linarith) (by linarith) hhi).trans
      (le_atanhUp 64 k _ (by linarith) h₁)
    have hbb := add_le_addUp (atanhUp 64 k (sqrtUp k r.hi)) (atanhUp 64 k (sqrtUp k r.hi))
    have hX : Bracket.Holds ⟨_, _⟩ X := ⟨haa.trans (by linarith), le_trans (by linarith) hbb⟩
    exact ⟨(hX.max (Bracket.holds_point l)).min (Bracket.holds_point u),
      (hX.neg.max (Bracket.holds_point l)).min (Bracket.holds_point u)⟩
  · -- it is not: the clipped values end at the bounds
    have hR : toReal (maximum (absolute l) (absolute u)) = max |toReal l| |toReal u| := by
      rw [toReal_maximum, toReal_absolute, toReal_absolute]
    have h₁ : toReal u ≤ max |toReal l| |toReal u| := (le_abs_self _).trans (le_max_right _ _)
    have h₂ : -toReal l ≤ max |toReal l| |toReal u| := (neg_le_abs _).trans (le_max_left _ _)
    simp only [Bracket.Holds, Bracket.max, Bracket.min, Bracket.point, Neg.neg, toReal_minimum,
      toReal_maximum, toReal_neg, hR]
    refine ⟨⟨min_le_min_right _ (max_le_max_right _ (haa.trans (by linarith))),
      le_min (min_le_of_right_le (h₁.trans (le_max_left _ _))) (min_le_right _ _)⟩,
      ⟨le_min (min_le_of_left_le (max_le ?_ (le_max_right _ _))) (min_le_right _ _),
        min_le_min_right _ (max_le_max_right _ (neg_le_neg (haa.trans (by linarith))))⟩⟩
    exact (neg_le.mpr h₂).trans (le_max_right _ _)

/-- The derivative at the chosen point is held. -/
private theorem aux_moved {M D' M' X : Bracket 𝕋} {m d m' x : ℝ} (hM : M.Holds m)
    (hD : D'.Holds d) (hM' : M'.Holds m') (hX : X.Holds x) (e : 𝕋) :
    (step_moved M D' M' X e).Holds
      ((if x = toReal e then d - m else 0) - x * m') := by
  have h := (hX.isLe (Bracket.holds_point e)).both ((Bracket.holds_point e).isLe hX)
  rw [← le_antisymm_iff] at h
  exact (h.pick (fun _ => hD.sub hM) fun _ => Bracket.holds_zero).sub (hX.mul hM')

/-- The clamped slope is positive. -/
private theorem aux_slope_pos (l u : ℝ) (y : ℝ) :
    0 < max (Real.sigmoid l * (1 - Real.sigmoid u)) y := by
  rw [← Real.sigmoid_neg]
  exact (mul_pos (Real.sigmoid_pos l) (Real.sigmoid_pos _)).trans_le (le_max_left _ _)


variable [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem secantLineJacobianFloat_outer (k : ℕ) (w : 𝕋) {l u : 𝕋}
    (hlu : 0 < toReal (subDown u l)) : -- --- CONCL ---
    (secantLineJacobianFloat k w l u).Holds
      (secantLineJacobian (toReal w) (toReal l) (toReal u)) := by -- --- PROOF ---
  classical
  have hL := Bracket.holds_point l
  have hU := Bracket.holds_point u
  have h1 := Bracket.holds_one (𝕋 := 𝕋)
  have h0 := Bracket.holds_zero (𝕋 := 𝕋)
  -- the sigmoid at the ends
  have htl := hL.neg.sigmoid k
  rw [Real.sigmoid_neg] at htl
  have hsu := hU.sigmoid k
  have hsl := h1.sub htl
  rw [sub_sub_cancel] at hsl
  have htu := h1.sub hsu
  have hdl := hsl.mul (h1.sub hsl)
  have hdu := hsu.mul htu
  -- the slope and its derivatives
  have hlow := hsl.mul htu
  have hhigh := hsu.mul htl
  have hw := hU.sub hL
  have hsec := (hsu.sub hsl).quot hw hlu
  have hm := hlow.max (hhigh.min hsec)
  have habove := (hsec.isLe hhigh).not.both (hhigh.isLe hlow).not
  rw [not_le, not_le] at habove
  have hin := hlow.isLe hsec
  have hml := habove.pick (fun _ => (hsu.mul hdl).neg) fun _ =>
    hin.pick (fun _ => (hm.sub hdl).quot hw hlu) fun _ => htu.mul hdl
  have hmu := habove.pick (fun _ => htl.mul hdu) fun _ =>
    hin.pick (fun _ => (hdu.sub hm).quot hw hlu) fun _ => (hsl.mul hdu).neg
  -- the clipped stationary points, and the sigmoid there
  obtain ⟨hp, hq⟩ := aux_clippedPoints k l u hm (aux_slope_pos _ _ _)
  have hgp := (hp.sigmoid k).sub (hm.mul hp)
  have hgq := (hq.sigmoid k).sub (hm.mul hq)
  have ht := hgp.isLe (hsl.sub (hm.mul hL)) |>.not
  have hb := (hsu.sub (hm.mul hU)).isLe hgq |>.not
  rw [not_le] at ht hb
  have htop := ht.pick (fun _ => hp) fun _ => hL
  have hbot := hb.pick (fun _ => hq) fun _ => hU
  -- the derivatives there and the rounding's share
  have htL := aux_moved hm hdl hml htop l
  have htU := aux_moved hm hdu hmu htop u
  have hbL := aux_moved hm hdl hml hbot l
  have hbU := aux_moved hm hdu hmu hbot u
  have hreach := hL.abs.max hU.abs
  have hleft := hU.abs.isLe hL.abs
  have hshL := (hml.mul hreach).add (hleft.pick (fun _ => hm.mul hL.sign) fun _ => h0)
  have hshU := (hmu.mul hreach).add (hleft.pick (fun _ => h0) fun _ => hm.mul hU.sign)
  have hw' := Bracket.holds_point w
  exact ⟨hml, hmu, (htL.add hbL).half, (htU.add hbU).half,
    (htL.sub hbL).half.add (hshL.mul hw'), (htU.sub hbU).half.add (hshU.mul hw')⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

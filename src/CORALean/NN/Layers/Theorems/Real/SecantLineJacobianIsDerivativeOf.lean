module

public import CORALean.NN.Layers.Definitions.ApproxErrorRelaxation
public import CORALean.NN.Layers.Definitions.LineJacobianIsDerivativeOf
public import CORALean.NN.Layers.Operations.SecantLineJacobian
public import CORALean.NN.Layers.Theorems.Real.ApproxErrorEnclosure
public import CORALean.NN.Layers.Theorems.Real.ApproxErrorSigmoid
public import CORALean.NN.Layers.Theorems.Real.Basic
public import CORALean.NN.Layers.Theorems.Real.HasDerivAtApproxErrorLowSigmoid
public import CORALean.NN.Layers.Theorems.Real.SigmoidDerivSShape
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-!
# The derivatives of the sigmoid's secant line are its derivatives

For `l < u` the line of [1, Alg. 1] for the sigmoid (`Real.approxErrorRelaxation`), its error
widened by the rounding's share `w (1 + m max(|l|, |u|))`, has the derivatives of
`secantLineJacobian`. The line itself has no kink there; the share has one where `|l| = |u|`.

## Inputs
* `w` – the rounding's share
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* `hlu` – the bounds are in order and not equal
* `hw` – there is no share, or the bounds' sizes differ

## Conclusion
* the six numbers are the line's derivatives

## References

* [1] [L. Koller, T. Ladner and M. Althoff. "Set-Based Training for Neural Network Verification".
      Transactions on Machine Learning Research,
      2025.](../../../../../../references/2025/koller-tmlr-set-based-training.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Real (sigmoid sigmoidDeriv sigmoid_neg secantSlope hasDerivAt_sigmoid approxErrorRelaxation
  sigmoidDeriv_sShape eq_pm_artanh_of_sigmoidDeriv)


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The secant's slope is a value of the derivative strictly between the ends. -/
private theorem aux_slope {l u : ℝ} (hlu : l < u) :
    ∃ x ∈ Set.Ioo l u, sigmoidDeriv x = secantSlope sigmoid l u := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope sigmoid sigmoidDeriv hlu
    (fun z _ => (hasDerivAt_sigmoid z).continuousAt.continuousWithinAt)
    fun z _ => hasDerivAt_sigmoid z
  exact ⟨x, hx, h⟩

/-- `σ` rises strictly. -/
private theorem aux_strictMono : StrictMono sigmoid := fun x y h => by
  unfold Real.sigmoid
  have := Real.exp_lt_exp.mpr (neg_lt_neg h)
  exact inv_strictAnti₀ (by positivity) (by linarith)

/-- `σ(x) - m x` rises between the stationary points. -/
private theorem aux_mono {m X : ℝ} (hX : sigmoidDeriv X = m) : -- --- CONCL ---
    MonotoneOn (fun x => sigmoid x - m * x) (Set.Icc (-X) X) := by -- --- PROOF ---
  have hd : ∀ z, HasDerivAt (fun x => sigmoid x - m * x) (sigmoidDeriv z - m) z := fun z =>
    (hasDerivAt_sigmoid z).sub (by simpa using (hasDerivAt_id z).const_mul m)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
  rw [interior_Icc] at hz
  rw [(hd z).deriv, sub_nonneg, ← hX]
  -- the derivative is even and falls away from zero
  rcases le_total 0 z with h | h
  · exact sigmoidDeriv_sShape.anti h hz.2.le
  · rw [← sigmoidDeriv_sShape.even z]
    exact sigmoidDeriv_sShape.anti (neg_nonneg.mpr h) (by linarith [hz.1])

/-- The points that the definition picks: a maximizer and a minimizer over the interval. -/
private theorem aux_points {l u m : ℝ} (hlu : l < u) (hm : ∃ x, sigmoidDeriv x = m)
    (he : sigmoid l - m * l = sigmoid u - m * u) : -- --- CONCL ---
    let g := fun x => sigmoid x - m * x
    let X := 2 * Real.artanh (√(1 - 4 * m))
    let xt := min (max X l) u
    let xb := min (max (-X) l) u
    let top := if g l < g xt then xt else l
    let bot := if g xb < g u then xb else u
    (top ∈ Set.Icc l u ∧ ∀ z ∈ Set.Icc l u, g z ≤ g top) ∧
      (bot ∈ Set.Icc l u ∧ ∀ z ∈ Set.Icc l u, g bot ≤ g z) := by -- --- PROOF ---
  intro g X xt xb top bot
  obtain ⟨x, hx⟩ := hm
  have hX0 : 0 ≤ X := mul_nonneg zero_le_two (Real.artanh_nonneg (Real.sqrt_nonneg _))
  have hX : sigmoidDeriv X = m := by
    rcases (eq_pm_artanh_of_sigmoidDeriv hx).2.2 with h | h
    · rw [← hx, h]
    · rw [← hx, h, sigmoidDeriv_sShape.even]
  have hmono : MonotoneOn g (Set.Icc (-X) X) := aux_mono hX
  have hIcc : ∀ y, min (max y l) u ∈ Set.Icc l u := fun y =>
    ⟨le_min (le_max_right _ _) hlu.le, min_le_right _ _⟩
  -- the chosen values are the better of the two
  have htop : g l ≤ g top ∧ g xt ≤ g top := by
    simp only [top]; split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  have hbot : g bot ≤ g u ∧ g bot ≤ g xb := by
    simp only [bot]; split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  obtain ⟨⟨⟨p, hp, hp'⟩, hlow⟩, ⟨q, hq, hq'⟩, hup⟩ := Real.approxError_sigmoid m l u hlu.le
  -- the candidates of the paper's proposition
  have hleast : ∀ z ∈ Set.Icc l u, g p ≤ g z := fun z hz => by
    have := (Real.approxError_enclosure sigmoid (fun x => m * x) l u
      (fun z _ => ((hasDerivAt_sigmoid z).continuousAt.sub
        (by fun_prop)).continuousWithinAt) z hz).1
    rw [← hp'] at this
    simp only [g] at this ⊢
    linarith
  have hgreat : ∀ z ∈ Set.Icc l u, g z ≤ g q := fun z hz => by
    have := (Real.approxError_enclosure sigmoid (fun x => m * x) l u
      (fun z _ => ((hasDerivAt_sigmoid z).continuousAt.sub
        (by fun_prop)).continuousWithinAt) z hz).2
    rw [← hq'] at this
    simp only [g] at this ⊢
    linarith
  -- each candidate's value lies between the chosen ones
  refine ⟨⟨?_, fun z hz => (hgreat z hz).trans ?_⟩, ?_, fun z hz => le_trans ?_ (hleast z hz)⟩
  · simp only [top]; split_ifs
    exacts [hIcc X, ⟨le_rfl, hlu.le⟩]
  · rcases hq with ⟨rfl | rfl | rfl | hqu, hqI⟩
    · have h₁ : xt = X := (congrArg (min · u) (max_eq_left hqI.1)).trans (min_eq_left hqI.2)
      exact (congrArg g h₁.symm).le.trans htop.2
    · have h₁ : l ≤ X := hqI.1.trans (by linarith)
      refine (hmono ⟨le_rfl, by linarith⟩ ⟨le_min (le_max_of_le_left (by linarith)) hqI.2,
        ?_⟩ (le_min (le_max_of_le_left (by linarith)) hqI.2)).trans htop.2
      exact (min_le_left _ _).trans (max_le le_rfl h₁)
    · exact htop.1
    · rw [Set.mem_singleton_iff.mp hqu]
      exact he.symm.le.trans htop.1
  · simp only [bot]; split_ifs
    exacts [hIcc (-X), ⟨hlu.le, le_rfl⟩]
  · rcases hp with ⟨rfl | rfl | rfl | hpu, hpI⟩
    -- the least: `X` lies above the clipped `-X`
    · have h₁ : -X ≤ u := le_trans (by linarith) hpI.2
      refine hbot.2.trans (hmono ⟨le_min (le_max_left _ _) h₁, ?_⟩ ⟨by linarith, le_rfl⟩ ?_) <;>
        exact (min_le_left _ _).trans (max_le (by linarith) hpI.1)
    · have h₁ : xb = -X := (congrArg (min · u) (max_eq_left hpI.1)).trans (min_eq_left hpI.2)
      exact hbot.2.trans (congrArg g h₁).le
    · exact hbot.1.trans he.symm.le
    · rw [Set.mem_singleton_iff.mp hpu]
      exact hbot.1

/-- The clamp of the slope and its cases do not act where `l < u`. -/
private theorem aux_unclamped {l u : ℝ} (hlu : l < u) : -- --- CONCL ---
    sigmoid l * (1 - sigmoid u) < secantSlope sigmoid l u ∧
      secantSlope sigmoid l u < sigmoid u * (1 - sigmoid l) := by -- --- PROOF ---
  obtain ⟨x, hx, h⟩ := aux_slope hlu
  have h₁ := aux_strictMono hx.1
  have h₂ := aux_strictMono hx.2
  have h₃ : 0 < sigmoid l := Real.sigmoid_pos l
  have h₄ : 0 < 1 - sigmoid u := by rw [← sigmoid_neg]; exact Real.sigmoid_pos _
  rw [← h, sigmoidDeriv, sigmoid_neg]
  constructor <;> nlinarith

/-- One end or the other, as a sum. -/
private theorem aux_split {x l u p q a b : ℝ} (h : l ≠ u) :
    (if x = l then p * a else if x = u then q * b else 0) =
      (if x = l then p else 0) * a + (if x = u then q else 0) * b := by
  split_ifs with h₁ h₂
  · exact absurd (h₁.symm.trans h₂) h
  all_goals ring

/-- The derivative of the rounding's share. -/
private theorem aux_share {w l u m ml mu a' b' t : ℝ} {a b M : ℝ → ℝ} (hw : w = 0 ∨ |l| ≠ |u|)
    (hal : a t = l) (hbu : b t = u) (hMm : M t = m) (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hM : HasDerivAt M (ml * a' + mu * b') t) : -- --- CONCL ---
    HasDerivAt (fun s => (1 + M s * max |a s| |b s|) * w)
      ((ml * max |l| |u| + if |u| ≤ |l| then m * SignType.sign l else 0) * w * a' +
        (mu * max |l| |u| + if |u| ≤ |l| then 0 else m * SignType.sign u) * w * b')
      t := by -- --- PROOF ---
  rcases hw with rfl | hw
  · simpa using hasDerivAt_const t (0 : ℝ)
  subst hal hbu hMm
  -- the larger size is one end's near `t`
  have key : ∀ {c : ℝ → ℝ} {c' : ℝ}, HasDerivAt c c' t → c t ≠ 0 →
      (∀ᶠ s in nhds t, max |a s| |b s| = |c s|) →
      HasDerivAt (fun s => (1 + M s * max |a s| |b s|) * w)
        (((ml * a' + mu * b') * |c t| + M t * (SignType.sign (c t) * c')) * w) t :=
    fun hc h0 hev => by
      have h₁ := (hM.fun_mul ((hasDerivAt_abs h0).comp t hc)).const_add 1 |>.mul_const w
      exact h₁.congr_of_eventuallyEq (hev.mono fun s hs => by simp only [hs, Function.comp_apply])
  rcases lt_or_gt_of_ne hw with h | h
  · refine (key hb (fun h0 => ?_) ?_).congr_deriv ?_
    · rw [h0, abs_zero] at h; exact absurd h (abs_nonneg _).not_gt
    · filter_upwards [ha.continuousAt.abs.eventually_lt hb.continuousAt.abs h] with s hs
      exact max_eq_right hs.le
    · rw [if_neg h.not_ge, if_neg h.not_ge, max_eq_right h.le]; ring
  · refine (key ha (fun h0 => ?_) ?_).congr_deriv ?_
    · rw [h0, abs_zero] at h; exact absurd h (abs_nonneg _).not_gt
    · filter_upwards [hb.continuousAt.abs.eventually_lt ha.continuousAt.abs h] with s hs
      exact max_eq_left hs.le
    · rw [if_pos h.le, if_pos h.le, max_eq_left h.le]; ring


-- =======================================  MAIN THEOREM  ======================================= --

theorem secantLineJacobian_isDerivativeOf {w l u : ℝ} (hlu : l < u)
    (hw : w = 0 ∨ |l| ≠ |u|) : -- --- CONCL ---
    (secantLineJacobian w l u).IsDerivativeOf
      { approxErrorRelaxation sigmoid with
        error := fun l u => (approxErrorRelaxation sigmoid).error l u +
          (1 + secantSlope sigmoid l u * max |l| |u|) * w } l u := by -- --- PROOF ---
  intro a b a' b' t hal hbu ha hb
  have h : a t < b t := by rwa [hal, hbu]
  have hd : ∀ x, sigmoid x * (1 - sigmoid x) = sigmoidDeriv x := fun x => by
    rw [sigmoidDeriv, sigmoid_neg]
  -- the slope is the secant's, without the clamp
  obtain ⟨hlow, hhigh⟩ := aux_unclamped hlu
  set m := secantSlope sigmoid l u with hm
  have hm' : (sigmoid u - sigmoid l) / (u - l) = m := rfl
  have he : sigmoid l - m * l = sigmoid u - m * u := by
    have : m * (u - l) = sigmoid u - sigmoid l := div_mul_cancel₀ _ (sub_pos.mpr hlu).ne'
    linarith
  obtain ⟨x, -, hx⟩ := aux_slope hlu
  have hslope := Real.hasDerivAt_secantSlope hasDerivAt_sigmoid ha hb h
  simp only [secantLineJacobian, hd, hm', min_eq_right hhigh.le, max_eq_right hlow.le,
    hhigh.not_gt, false_and, if_false, if_pos hlow.le]
  obtain ⟨⟨htI, ht⟩, hbI, hb'⟩ := aux_points hlu ⟨x, hx⟩ he
  -- the points where the difference is largest and least
  generalize (if sigmoid l - m * l < _ then _ else l) = top at htI ht ⊢
  generalize (if _ < sigmoid u - m * u then _ else u) = bot at hbI hb' ⊢
  subst hal hbu
  have hup := Real.hasDerivAt_approxErrorUp_sigmoid ha hb h hslope htI ht
  have hlo := Real.hasDerivAt_approxErrorLow_sigmoid ha hb h hslope hbI hb'
  rw [aux_split h.ne] at hup hlo
  exact ⟨hslope, ((hlo.fun_add hup).div_const 2).congr_deriv (by ring),
    (((hup.fun_sub hlo).div_const 2).fun_add
      (aux_share hw rfl rfl rfl ha hb hslope)).congr_deriv (by ring)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

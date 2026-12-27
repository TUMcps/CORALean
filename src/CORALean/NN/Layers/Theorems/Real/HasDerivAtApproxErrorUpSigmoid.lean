module

public import CORALean.Global.HasDerivAtSSup
public import CORALean.NN.Layers.Definitions.ApproxError
public import CORALean.NN.Layers.Theorems.Real.AbsSigmoidDerivLeOne
public import CORALean.NN.Layers.Theorems.Real.EqPmArtanhOfSigmoidDeriv
public import CORALean.NN.Layers.Theorems.Real.HasDerivAtSecantSlope
public import CORALean.NN.Layers.Theorems.Real.HasDerivAtSigmoid
public import CORALean.NN.Layers.Theorems.Real.SigmoidNeg
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The derivative of the sigmoid's largest distance to its secant

For `l < u` the maximum of `σ(x) - m x` over `[l, u]`, `m` the secant's slope, is differentiable in
the ends without a further hypothesis. By Danskin's theorem (`hasDerivAt_sSup`): two maximizers can
only be the two ends, where the difference has one value at all ends, so they share a derivative.
At a maximizer `x` it is `-x m'`, and at an end also `σ'(x) - m` times the end's derivative.

## Inputs
* `a` – the lower end
* `b` – the upper end
* `a'` – its derivative
* `b'` – the upper end's derivative
* `m'` – the slope's derivative
* `t` – where the ends are differentiated
* `x` – a maximizer

## Hypotheses
* `ha` – the lower end has its derivative
* `hb` – the upper end has its derivative
* `h` – the ends are in order
* `hm` – the slope has its derivative
* `hx` – the maximizer is in the interval
* `hmax` – it is a maximizer

## Conclusion
* the largest distance has the derivative
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Asymptotics Filter


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The distance of the sigmoid from its tangent: its derivative has the Lipschitz constant 1. -/
private theorem aux_tangent (x y : ℝ) : -- --- CONCL ---
    |sigmoid x - sigmoid y - sigmoidDeriv y * (x - y)| ≤ (x - y) ^ 2 := by -- --- PROOF ---
  -- the sigmoid lies in `(0, 1)`, and it and its derivative have the Lipschitz constant 1
  have h01 : ∀ z, 0 < sigmoid z ∧ sigmoid z < 1 := fun z => by
    have hp : ∀ z, 0 < sigmoid z := fun z => by unfold sigmoid; positivity
    exact ⟨hp z, by have := hp (-z); rw [sigmoid_neg] at this; linarith⟩
  have hd : ∀ z, sigmoidDeriv z = sigmoid z * (1 - sigmoid z) := fun z => by
    rw [sigmoidDeriv, sigmoid_neg]
  have hσ : ∀ a b, |sigmoid a - sigmoid b| ≤ |a - b| := fun a b => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (s := Set.univ)
      (fun z _ => (hasDerivAt_sigmoid z).hasDerivWithinAt) (fun z _ => ?_) convex_univ
      (Set.mem_univ b) (Set.mem_univ a)
    · simpa using this
    · rw [hd, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [h01 z]
  have hσ' : ∀ a b, |sigmoidDeriv a - sigmoidDeriv b| ≤ |a - b| := fun a b => by
    refine le_trans ?_ (hσ a b)
    rw [hd, hd, show sigmoid a * (1 - sigmoid a) - sigmoid b * (1 - sigmoid b) =
      (sigmoid a - sigmoid b) * (1 - sigmoid a - sigmoid b) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    constructor <;> linarith [h01 a, h01 b]
  -- the mean value theorem for the difference to the tangent on the segment
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := |x - y|)
    (f := fun z => sigmoid z - sigmoidDeriv y * z) (f' := fun z => sigmoidDeriv z - sigmoidDeriv y)
    (s := Set.uIcc y x)
    (fun z _ => ((hasDerivAt_sigmoid z).sub
      (by simpa using (hasDerivAt_id z).const_mul (sigmoidDeriv y))).hasDerivWithinAt)
    (fun z hz => (hσ' z y).trans (Set.abs_sub_left_of_mem_uIcc hz)) (convex_uIcc y x)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at this
  convert this using 2
  ring

/-- Two maximizers of the difference to the secant are the two ends: with one in the open interval
the derivative would take the secant's slope three times. -/
private theorem aux_ends {l u x y : ℝ} (hxy : x < y) (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    (hlu : l < u) (hm : ∀ z ∈ Set.Icc l u, sigmoid z - secantSlope sigmoid l u * z ≤
      sigmoid x - secantSlope sigmoid l u * x)
    (he : sigmoid x - secantSlope sigmoid l u * x =
      sigmoid y - secantSlope sigmoid l u * y) : -- --- CONCL ---
    x = l ∧ y = u := by -- --- PROOF ---
  set m := secantSlope sigmoid l u with hmd
  set g : ℝ → ℝ := fun z => sigmoid z - m * z with hg
  have hd : ∀ z, HasDerivAt g (sigmoidDeriv z - m) z := fun z =>
    (hasDerivAt_sigmoid z).sub (by simpa using (hasDerivAt_id z).const_mul m)
  have hc : ∀ s : Set ℝ, ContinuousOn g s := fun s z _ => (hd z).continuousAt.continuousWithinAt
  -- the secant takes the same value at both ends
  have hends : g l = g u := by
    have : m * (u - l) = sigmoid u - sigmoid l := by
      rw [hmd, secantSlope, div_mul_cancel₀ _ (sub_pos.mpr hlu).ne']
    simp only [hg]; linarith
  -- between two points of one value lies a stationary point, and there are at most two of them
  have hrolle : ∀ {p q}, p < q → g p = g q → ∃ z ∈ Set.Ioo p q, sigmoidDeriv z = m :=
    fun hpq h => by
      obtain ⟨z, hz, h'⟩ := exists_hasDerivAt_eq_zero hpq (hc _) h fun z _ => hd z
      exact ⟨z, hz, sub_eq_zero.mp h'⟩
  have hthree : ∀ {p q r}, p < q → q < r → sigmoidDeriv p = m → sigmoidDeriv q = m →
      sigmoidDeriv r = m → False := fun h₁ h₂ hp hq hr => by
    rcases (eq_pm_artanh_of_sigmoidDeriv hp).2.2 with h | h <;>
    rcases (eq_pm_artanh_of_sigmoidDeriv hq).2.2 with h' | h' <;>
    rcases (eq_pm_artanh_of_sigmoidDeriv hr).2.2 with h'' | h'' <;> linarith
  have hfermat : ∀ z ∈ Set.Ioo l u, g z = g x → sigmoidDeriv z = m := fun z hz h => by
    have : IsLocalMax g z := by
      filter_upwards [Icc_mem_nhds hz.1 hz.2] with w hw
      exact h ▸ hm w hw
    exact sub_eq_zero.mp (this.hasDerivAt_eq_zero (hd z))
  -- a maximizer in the open interval is stationary, so each case but the ends gives three
  have hgxy : g x = g y := he
  have hlm : g l ≤ g x := hm l ⟨le_rfl, hlu.le⟩
  obtain ⟨z, hz, hz'⟩ := hrolle hxy hgxy
  rcases hx.1.eq_or_lt with hxl | hxl <;> rcases hy.2.eq_or_lt with hyu | hyu
  · exact ⟨hxl.symm, hyu⟩
  · obtain ⟨z₂, h₂, h₂'⟩ := hrolle hyu (by rw [← hgxy, ← hxl, hends])
    exact (hthree hz.2 h₂.1 hz' (hfermat y ⟨hxl ▸ hxy, hyu⟩ hgxy.symm) h₂').elim
  · obtain ⟨z₂, h₂, h₂'⟩ := hrolle hxl (by rw [hgxy, hyu, hends])
    exact (hthree h₂.2 hz.1 h₂' (hfermat x ⟨hxl, hyu ▸ hxy⟩ rfl) hz').elim
  · exact (hthree hz.1 hz.2 (hfermat x ⟨hxl, hxy.trans hyu⟩ rfl) hz'
      (hfermat y ⟨hxl.trans hxy, hyu⟩ hgxy.symm)).elim

/-- The family over `[0, 1]` that runs through `[a s, b s]` expands uniformly at `t`. -/
private theorem aux_expand {a b m : ℝ → ℝ} {a' b' m' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hm : HasDerivAt m m' t) (ε : ℝ) (hε : 0 < ε) : -- --- CONCL ---
    ∀ᶠ s in nhds t, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      |(sigmoid (a s + θ * (b s - a s)) - m s * (a s + θ * (b s - a s))) -
          (sigmoid (a t + θ * (b t - a t)) - m t * (a t + θ * (b t - a t))) -
        ((sigmoidDeriv (a t + θ * (b t - a t)) - m t) * ((1 - θ) * a' + θ * b') -
          m' * (a t + θ * (b t - a t))) * (s - t)| ≤ ε * |s - t| := by -- --- PROOF ---
  -- everything is small against `s - t`, uniformly in `θ`
  let F : Filter (ℝ × ℝ) := nhds t ×ˢ 𝓟 (Set.Icc 0 1)
  have hF : Tendsto Prod.fst F (nhds t) := tendsto_fst
  have hK : ∀ᶠ p in F, p.2 ∈ Set.Icc (0:ℝ) 1 := tendsto_snd.eventually (mem_principal_self _)
  have hst : (fun p : ℝ × ℝ => p.1 - t) =o[F] fun _ => (1:ℝ) := by
    rw [isLittleO_one_iff]
    exact ((tendsto_id.sub_const t).comp hF).trans (by simp)
  have small : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t →
      (fun p : ℝ × ℝ => f p.1 - f t - f' * (p.1 - t)) =o[F] fun p => p.1 - t := fun h => by
    simpa [Function.comp_def, mul_comm] using (hasDerivAt_iff_isLittleO.mp h).comp_tendsto hF
  have big : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t →
      (fun p : ℝ × ℝ => f p.1 - f t) =O[F] fun p => p.1 - t := fun h =>
    h.isBigO_sub.comp_tendsto hF
  -- the bounded factors
  have hθ : (fun p : ℝ × ℝ => p.2) =O[F] fun _ => (1:ℝ) :=
    IsBigO.of_bound 1 (hK.mono fun p h => by simpa [abs_of_nonneg h.1] using h.2)
  have hθ' : (fun p : ℝ × ℝ => 1 - p.2) =O[F] fun _ => (1:ℝ) :=
    (isBigO_refl _ _).sub hθ
  have hy : (fun p : ℝ × ℝ => a t + p.2 * (b t - a t)) =O[F] fun _ => (1:ℝ) :=
    (isBigO_const_const _ one_ne_zero _).add
      (by simpa using hθ.mul (isBigO_const_const (b t - a t) one_ne_zero F))
  have hσ : (fun p : ℝ × ℝ => sigmoidDeriv (a t + p.2 * (b t - a t)) - m t) =O[F]
      fun _ => (1:ℝ) :=
    (IsBigO.of_bound 1 (.of_forall fun p => by
      simpa using abs_sigmoidDeriv_le_one _)).sub (isBigO_const_const _ one_ne_zero _)
  -- the point's move, to first order
  let Δ : ℝ × ℝ → ℝ := fun p => (1 - p.2) * (a p.1 - a t) + p.2 * (b p.1 - b t)
  have hΔ : Δ =O[F] fun p => p.1 - t := by
    have := (hθ'.mul (big ha)).add (hθ.mul (big hb))
    simpa only [one_mul] using this
  have hΔ' : (fun p => Δ p - ((1 - p.2) * a' + p.2 * b') * (p.1 - t)) =o[F] fun p => p.1 - t := by
    have := (hθ'.mul_isLittleO (small ha)).add (hθ.mul_isLittleO (small hb))
    simp only [one_mul] at this
    exact this.congr_left fun p => by simp only [Δ]; ring
  have hΔ1 : Δ =o[F] fun _ => (1:ℝ) := hΔ.trans_isLittleO hst
  -- the sigmoid's remainder and the slope's
  have hR : (fun p => sigmoid (a p.1 + p.2 * (b p.1 - a p.1)) -
      sigmoid (a t + p.2 * (b t - a t)) - sigmoidDeriv (a t + p.2 * (b t - a t)) * Δ p) =o[F]
      fun p => p.1 - t := by
    refine IsBigO.trans_isLittleO (g := fun p => Δ p * Δ p) (IsBigO.of_bound 1 (.of_forall ?_))
      (by simpa using hΔ1.mul_isBigO hΔ)
    intro p
    have h := aux_tangent (a p.1 + p.2 * (b p.1 - a p.1)) (a t + p.2 * (b t - a t))
    have he : a p.1 + p.2 * (b p.1 - a p.1) - (a t + p.2 * (b t - a t)) = Δ p := by
      simp only [Δ]; ring
    rw [he] at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_self, one_mul, ← sq]
    exact h
  have h₁ : (fun p => (sigmoidDeriv (a t + p.2 * (b t - a t)) - m t) *
      (Δ p - ((1 - p.2) * a' + p.2 * b') * (p.1 - t))) =o[F] fun p => p.1 - t := by
    simpa using hσ.mul_isLittleO hΔ'
  -- the point times the slope's remainder, and the product of the two moves
  have h₂ : (fun p : ℝ × ℝ => (a t + p.2 * (b t - a t)) * (m p.1 - m t - m' * (p.1 - t))) =o[F]
      fun p => p.1 - t := by simpa using hy.mul_isLittleO (small hm)
  have h₃ : (fun p : ℝ × ℝ => Δ p * (m p.1 - m t)) =o[F] fun p => p.1 - t := by
    simpa using hΔ1.mul_isBigO (big hm)
  have h := isLittleO_iff.mp (((hR.add h₁).sub h₂).sub h₃) hε
  refine (eventually_prod_principal_iff.mp h).mono fun s hs θ hθ => ?_
  refine (le_of_eq (congrArg _ ?_)).trans (hs θ hθ)
  simp only [Δ]
  ring


-- =======================================  MAIN THEOREM  ======================================= --

/-- At a maximizer `x` the largest distance moves by `-x m'`, and by the end where `x` is one. -/
theorem hasDerivAt_approxErrorUp_sigmoid {a b : ℝ → ℝ} {a' b' m' t x : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (h : a t < b t)
    (hm : HasDerivAt (fun s => secantSlope sigmoid (a s) (b s)) m' t)
    (hx : x ∈ Set.Icc (a t) (b t))
    (hmax : ∀ z ∈ Set.Icc (a t) (b t), sigmoid z - secantSlope sigmoid (a t) (b t) * z ≤
      sigmoid x - secantSlope sigmoid (a t) (b t) * x) : -- --- CONCL ---
    HasDerivAt (fun s => approxErrorUp sigmoid (fun x => secantSlope sigmoid (a s) (b s) * x)
        (a s) (b s))
      ((if x = a t then (sigmoidDeriv (a t) - secantSlope sigmoid (a t) (b t)) * a' else
        if x = b t then (sigmoidDeriv (b t) - secantSlope sigmoid (a t) (b t)) * b' else 0) -
          x * m') t := by -- --- PROOF ---
  set m : ℝ → ℝ := fun s => secantSlope sigmoid (a s) (b s) with hmd
  have hw : 0 < b t - a t := sub_pos.mpr h
  have hc : Continuous sigmoid := continuous_iff_continuousAt.mpr fun z =>
    (hasDerivAt_sigmoid z).continuousAt
  have hc' : Continuous sigmoidDeriv := hc.mul (hc.comp continuous_neg)
  -- the derivative at the maximizer `y`
  let d : ℝ → ℝ := fun y => (if y = a t then (sigmoidDeriv (a t) - m t) * a' else
    if y = b t then (sigmoidDeriv (b t) - m t) * b' else 0) - y * m'
  -- `m'` is the chain rule's
  have hm' : m' * (b t - a t) = (m t - sigmoidDeriv (a t)) * a' +
      (sigmoidDeriv (b t) - m t) * b' := by
    rw [hm.unique (hasDerivAt_secantSlope hasDerivAt_sigmoid ha hb h)]
    simp only [hmd]
    field_simp
  have hends : d (a t) = d (b t) := by
    simp only [d, if_true, if_neg h.ne']
    linarith
  -- all maximizers share it
  have huniq : ∀ y ∈ Set.Icc (a t) (b t),
      (∀ z ∈ Set.Icc (a t) (b t), sigmoid z - m t * z ≤ sigmoid y - m t * y) → d y = d x := by
    intro y hy hmy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · obtain ⟨h₁, h₂⟩ := aux_ends hxy hx hy h hmax ((hmy x hx).antisymm (hmax y hy))
      rw [h₁, h₂, hends]
    · rfl
    · obtain ⟨h₁, h₂⟩ := aux_ends hxy hy hx h hmy ((hmax y hy).antisymm (hmy x hx))
      rw [h₁, h₂, hends]
  -- the maximum over `[a s, b s]` is one over `[0, 1]`
  have hpt : ∀ θ ∈ Set.Icc (0:ℝ) 1, a t + θ * (b t - a t) ∈ Set.Icc (a t) (b t) := fun θ hθ =>
    ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
  have himage : ∀ᶠ s in nhds t, approxErrorUp sigmoid (fun x => m s * x) (a s) (b s) =
      sSup ((fun θ => sigmoid (a s + θ * (b s - a s)) - m s * (a s + θ * (b s - a s))) ''
        Set.Icc 0 1) := by
    filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt h] with s hs
    have hs' : 0 < b s - a s := sub_pos.mpr hs
    rw [approxErrorUp]
    congr 1
    ext v
    -- the two parametrizations of the interval
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z - a s) / (b s - a s), ⟨div_nonneg (sub_nonneg.mpr hz.1) hs'.le,
        (div_le_one hs').mpr (by linarith [hz.2])⟩, ?_⟩
      have : a s + (z - a s) / (b s - a s) * (b s - a s) = z := by field_simp; ring
      simp only [this]
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨_, ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩, rfl⟩
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_sSup (d := d x)
    (D := fun θ => (sigmoidDeriv (a t + θ * (b t - a t)) - m t) * ((1 - θ) * a' + θ * b') -
      m' * (a t + θ * (b t - a t))) isCompact_Icc ⟨0, by simp⟩ (fun s => ?_) ?_
    (aux_expand ha hb hm) fun θ hθ hθm => ?_) himage
  · exact (hc.comp (by fun_prop) |>.sub (by fun_prop)).continuousOn
  · exact (((hc'.comp (by fun_prop)).sub continuous_const).mul (by fun_prop) |>.sub
      (by fun_prop)).continuousOn
  · -- a maximizer: an end, or a stationary point
    have hy := hpt θ hθ
    have hmy : ∀ z ∈ Set.Icc (a t) (b t), sigmoid z - m t * z ≤
        sigmoid (a t + θ * (b t - a t)) - m t * (a t + θ * (b t - a t)) := fun z hz => by
      have hz' : a t + (z - a t) / (b t - a t) * (b t - a t) = z := by field_simp; ring
      simpa only [hz'] using hθm ((z - a t) / (b t - a t))
        ⟨div_nonneg (sub_nonneg.mpr hz.1) hw.le, (div_le_one hw).mpr (by linarith [hz.2])⟩
    rw [← huniq _ hy hmy]
    -- `θ = 0`, `θ = 1` or in between
    simp only [d]
    split_ifs with h₁ h₂
    · have : θ = 0 := by
        have : θ * (b t - a t) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hw.ne'
      subst this; simp; ring
    · have : θ = 1 := by
        have : (θ - 1) * (b t - a t) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_right hw.ne']
      subst this; simp; ring
    · have hloc : IsLocalMax (fun z => sigmoid z - m t * z) (a t + θ * (b t - a t)) := by
        filter_upwards [Icc_mem_nhds (hy.1.lt_of_ne (Ne.symm h₁)) (hy.2.lt_of_ne h₂)] with z hz
        exact hmy z hz
      rw [hloc.hasDerivAt_eq_zero ((hasDerivAt_sigmoid _).sub
        (by simpa using (hasDerivAt_id _).const_mul (m t)))]
      ring

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

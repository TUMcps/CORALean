module

public import CORALean.NN.Layers.Theorems.Real.HasDerivAtApproxErrorUpSigmoid
public import CORALean.NN.Layers.Theorems.Real.SigmoidNeg

@[expose] public section

/-!
# The derivative of the sigmoid's least distance to its secant

The mirror image of `hasDerivAt_approxErrorUp_sigmoid`: by `σ(-x) = 1 - σ(x)` the minimum of
`σ(x) - m x` over `[l, u]` is one minus the maximum over `[-u, -l]`, at the same slope.

## Inputs
* `a` – the lower end
* `b` – the upper end
* `a'` – its derivative
* `b'` – the upper end's derivative
* `m'` – the slope's derivative
* `t` – where the ends are differentiated
* `x` – a minimizer

## Hypotheses
* `ha` – the lower end has its derivative
* `hb` – the upper end has its derivative
* `h` – the ends are in order
* `hm` – the slope has its derivative
* `hx` – the minimizer is in the interval
* `hmin` – it is a minimizer

## Conclusion
* the least distance has the derivative
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =======================================  MAIN THEOREM  ======================================= --

theorem hasDerivAt_approxErrorLow_sigmoid {a b : ℝ → ℝ} {a' b' m' t x : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (h : a t < b t)
    (hm : HasDerivAt (fun s => secantSlope sigmoid (a s) (b s)) m' t)
    (hx : x ∈ Set.Icc (a t) (b t))
    (hmin : ∀ z ∈ Set.Icc (a t) (b t), sigmoid x - secantSlope sigmoid (a t) (b t) * x ≤
      sigmoid z - secantSlope sigmoid (a t) (b t) * z) : -- --- CONCL ---
    HasDerivAt (fun s => approxErrorLow sigmoid (fun x => secantSlope sigmoid (a s) (b s) * x)
        (a s) (b s))
      ((if x = a t then (sigmoidDeriv (a t) - secantSlope sigmoid (a t) (b t)) * a' else
        if x = b t then (sigmoidDeriv (b t) - secantSlope sigmoid (a t) (b t)) * b' else 0) -
          x * m') t := by -- --- PROOF ---
  -- the slope, the derivative and the least distance of the mirrored interval
  have hslope : ∀ l u, secantSlope sigmoid (-u) (-l) = secantSlope sigmoid l u := fun l u => by
    rw [secantSlope, secantSlope, sigmoid_neg, sigmoid_neg]
    congr 1 <;> ring
  have hderiv : ∀ z, sigmoidDeriv (-z) = sigmoidDeriv z := fun z => by
    rw [sigmoidDeriv, sigmoidDeriv, neg_neg, mul_comm]
  have hlow : ∀ m l u : ℝ, l ≤ u → approxErrorLow sigmoid (fun x => m * x) l u =
      1 - approxErrorUp sigmoid (fun x => m * x) (-u) (-l) := fun m l u hlu => by
    have hc : ContinuousOn (fun x => sigmoid x - m * x) (Set.Icc (-u) (-l)) := fun z _ =>
      ((hasDerivAt_sigmoid z).continuousAt.sub (by fun_prop)).continuousWithinAt
    have hne : (Set.Icc (-u) (-l)).Nonempty := Set.nonempty_Icc.mpr (neg_le_neg hlu)
    -- the maximum's point mirrored is the minimum's
    obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMaxOn hne hc
    have hup : approxErrorUp sigmoid (fun x => m * x) (-u) (-l) = sigmoid y - m * y :=
      IsGreatest.csSup_eq ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hy' hz⟩
    have hy'' : -y ∈ Set.Icc l u := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [hup]
    refine IsLeast.csInf_eq ⟨⟨-y, hy'', ?_⟩, ?_⟩
    · simp only [sigmoid_neg]; ring
    · rintro _ ⟨z, hz, rfl⟩
      have : sigmoid (-z) - m * -z ≤ sigmoid y - m * y :=
        hy' ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [sigmoid_neg] at this
      simp only
      linarith
  -- the maximum's theorem at the mirrored ends
  have hm₂ : HasDerivAt (fun s => secantSlope sigmoid (-b s) (-a s)) m' t := by
    simpa only [hslope] using hm
  have := hasDerivAt_approxErrorUp_sigmoid (x := -x) hb.neg ha.neg (neg_lt_neg h) hm₂
    ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩ fun z hz => by
      rw [Pi.neg_apply, Pi.neg_apply] at hz
      have h₁ := hmin (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [sigmoid_neg] at h₁
      simp only [Pi.neg_apply, hslope, sigmoid_neg]
      linarith
  refine ((this.const_sub 1).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.neg_apply, neg_inj, hslope, hderiv]
    split_ifs with h₁ h₂ <;> first | (exfalso; linarith) | ring
  · filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt h] with s hs
    simp only [Pi.neg_apply, hslope, hlow _ _ _ hs.le]

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

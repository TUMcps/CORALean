module

public import CORALean.NN.Layers.Definitions.DeepZSShape
public import CORALean.NN.Layers.Definitions.LineJacobianIsDerivativeOf
public import CORALean.NN.Layers.Operations.SinghLineJacobian
public import CORALean.NN.Layers.Theorems.Real.DeepZSShapeSigmoidEncloses
public import CORALean.NN.Layers.Theorems.Real.SigmoidNeg
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The derivatives of Singh's line of the sigmoid are its derivatives

For `l < u` the line of [1, Thm. 3.2] for the sigmoid (`Real.deepZSShape`) has the derivatives of
`singhLineJacobian`, unless the ends have the same derivative (`l = -u`): there the smaller of the
two has a kink.

## Inputs
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* `hlu` – the bounds are in order and not equal
* `hne` – the sigmoid's derivatives at the ends differ

## Conclusion
* the six numbers are the line's derivatives

## References

* [1] [G. Singh, T. Gehr, M. Mirman, M. Püschel and M. Vechev. "Fast and Effective Robustness
      Certification". Advances in Neural Information Processing Systems,
      2018.](../../../../../../references/2018/singh-neurips-deepz.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Real (sigmoid sigmoidDeriv sigmoid_neg hasDerivAt_sigmoid deepZSShape)


-- =======================================  MAIN THEOREM  ======================================= --

theorem singhLineJacobian_isDerivativeOf {l u : ℝ} (hlu : l < u)
    (hne : sigmoidDeriv l ≠ sigmoidDeriv u) : -- --- CONCL ---
    (singhLineJacobian l u).IsDerivativeOf (deepZSShape sigmoid sigmoidDeriv)
      l u := by -- --- PROOF ---
  intro a b a' b' t hal hbu ha hb
  have h : a t < b t := by rwa [hal, hbu]
  have hd : ∀ x, sigmoid x * (1 - sigmoid x) = sigmoidDeriv x := fun x => by
    rw [sigmoidDeriv, sigmoid_neg]
  -- the second derivative
  have hdd : ∀ x, HasDerivAt sigmoidDeriv (sigmoidDeriv x * (1 - sigmoid x * 2)) x := fun x => by
    have := (hasDerivAt_sigmoid x).fun_mul ((hasDerivAt_sigmoid x).const_sub 1)
    simp only [hd] at this
    exact this.congr_deriv (by ring)
  -- the error is not negative, so the sign is `1`
  have hs : sigmoid l - min (sigmoidDeriv l) (sigmoidDeriv u) * l ≤
      sigmoid u - min (sigmoidDeriv l) (sigmoidDeriv u) * u := by
    have : 0 ≤ (deepZSShape sigmoid sigmoidDeriv).error l u := (abs_nonneg _).trans
      (Real.deepZSShape_sigmoid_encloses.sound (t := l) (l := l) (u := u) le_rfl hlu.le)
    simp only [deepZSShape, if_neg hlu.ne] at this
    linarith
  simp only [singhLineJacobian, hd, if_pos hs]
  subst hal hbu
  -- near `t` the ends stay in order
  have hev := ha.continuousAt.eventually_lt hb.continuousAt h
  have hda := (hdd (a t)).comp t ha
  have hdb := (hdd (b t)).comp t hb
  -- the slope moves with the end of the smaller derivative
  have hm : HasDerivAt (fun s => min (sigmoidDeriv (a s)) (sigmoidDeriv (b s)))
      ((if sigmoidDeriv (a t) ≤ sigmoidDeriv (b t) then
          sigmoidDeriv (a t) * (1 - sigmoid (a t) * 2) else 0) * a' +
        (if sigmoidDeriv (a t) ≤ sigmoidDeriv (b t) then 0 else
          sigmoidDeriv (b t) * (1 - sigmoid (b t) * 2)) * b') t := by
    rcases lt_or_gt_of_ne hne with h₁ | h₁
    · simp only [if_pos h₁.le, zero_mul, add_zero]
      exact hda.congr_of_eventuallyEq
        ((hda.continuousAt.eventually_lt hdb.continuousAt h₁).mono fun s hs => min_eq_left hs.le)
    · simp only [if_neg h₁.not_ge, zero_mul, zero_add]
      exact hdb.congr_of_eventuallyEq
        ((hdb.continuousAt.eventually_lt hda.continuousAt h₁).mono fun s hs => min_eq_right hs.le)
  -- the chain rule for the three parts
  have hfa := (hasDerivAt_sigmoid (a t)).comp t ha
  have hfb := (hasDerivAt_sigmoid (b t)).comp t hb
  refine ⟨hm.congr_of_eventuallyEq (hev.mono fun s hs => if_neg hs.ne),
    HasDerivAt.congr_of_eventuallyEq (((hfb.fun_add hfa).fun_sub
      (hm.fun_mul (hb.fun_add ha))).div_const 2 |>.congr_deriv ?_)
      (hev.mono fun s hs => if_neg hs.ne),
    HasDerivAt.congr_of_eventuallyEq (((hfb.fun_sub hfa).fun_sub
      (hm.fun_mul (hb.fun_sub ha))).div_const 2 |>.congr_deriv ?_)
      (hev.mono fun s hs => if_neg hs.ne)⟩ <;>
    ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

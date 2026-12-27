module

public import CORALean.NN.Layers.Definitions.LineJacobianIsDerivativeOf
public import CORALean.NN.Layers.Operations.DoubleRounding
public import CORALean.NN.Layers.Operations.LineJacobianDoubled
public import CORALean.NN.Layers.Operations.RelaxationOfAffineConj
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# The derivatives of tanh's line from those of the sigmoid's

For tanh as `2 σ(2 x) - 1` the line is `Relaxation.ofAffineConj` of the sigmoid's with a doubling on
either side (`tanhSecantRelaxation`, `tanhRelaxation`). Over the reals, where the doublings do not
round, the derivatives of the line on `[l, u]` are `LineJacobian.doubled` of those on `[2 l, 2 u]`.

## Inputs
* `J` – the derivatives of the inner line
* `R` – the inner line
* `c` – the shift
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* `h` – they are its derivatives at the doubled bounds

## Conclusion
* the doubled ones are the derivatives of the outer line
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem LineJacobian.IsDerivativeOf.doubled {J : LineJacobian ℝ} {R : Relaxation ℝ} {c l u : ℝ}
    (h : J.IsDerivativeOf R (l + l) (u + u)) : -- --- CONCL ---
    J.doubled.IsDerivativeOf
      (R.ofAffineConj doubleRounding doubleRounding c) l u := by -- --- PROOF ---
  -- the outer line over the reals
  have hs : ∀ l u : ℝ, (R.ofAffineConj doubleRounding doubleRounding c).slope l u =
      4 * R.slope (l + l) (u + u) := fun l u => by
    simp only [Relaxation.ofAffineConj, Relaxation.conjSlope, Relaxation.conjSlopeLow,
      Relaxation.conjSlopeHigh, doubleRounding, addUp, addDown, half]
    ring
  have ho : ∀ l u : ℝ, (R.ofAffineConj doubleRounding doubleRounding c).offset l u =
      2 * R.offset (l + l) (u + u) + c := fun l u => by
    simp only [Relaxation.ofAffineConj, Relaxation.conjOffset, Relaxation.conjOffsetLow,
      Relaxation.conjOffsetHigh, doubleRounding, addUp, addDown, half]
    ring
  -- without rounding the gaps vanish
  have he : ∀ l u : ℝ, (R.ofAffineConj doubleRounding doubleRounding c).error l u =
      2 * R.error (l + l) (u + u) := fun l u => by
    simp only [Relaxation.ofAffineConj, Relaxation.conjError, Relaxation.conjSlopeGap,
      Relaxation.conjSlope, Relaxation.conjSlopeLow, Relaxation.conjSlopeHigh,
      Relaxation.conjOffsetGap, Relaxation.conjOffset, Relaxation.conjOffsetLow,
      Relaxation.conjOffsetHigh, doubleRounding, addUp, addDown, mulUp, subUp, half, maximum, neg]
    ring_nf
    simp
  -- the chain rule through the doubled bounds
  intro a b a' b' t hal hbu ha hb
  obtain ⟨h₁, h₂, h₃⟩ := h (fun s => a s + a s) (fun s => b s + b s) (a' + a') (b' + b') t
    (by simp only [hal]) (by simp only [hbu]) (ha.fun_add ha) (hb.fun_add hb)
  simp only [hs, ho, he, LineJacobian.doubled]
  exact ⟨(h₁.const_mul 4).congr_deriv (by ring),
    ((h₂.const_mul 2).add_const c).congr_deriv (by ring), (h₃.const_mul 2).congr_deriv (by ring)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

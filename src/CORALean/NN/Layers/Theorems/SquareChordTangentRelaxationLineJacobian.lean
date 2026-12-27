module

public import CORALean.NN.Layers.Definitions.LineJacobianIsDerivativeOf
public import CORALean.NN.Layers.Operations.SquareChordTangentRelaxation
public import CORALean.NN.Layers.Operations.SquareLineJacobian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# The derivatives of the square's line are its derivatives

The line of `squareChordTangentRelaxation` over the reals, without rounding and without the margin
`w max(l², u²)` that pays for it, has the derivatives of `squareLineJacobian`, everywhere. With a
margin the error has a further term, which these derivatives leave out.

## Inputs
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* none

## Conclusion
* the six numbers are the line's derivatives
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem squareChordTangentRelaxation_lineJacobian (l u : ℝ) : -- --- CONCL ---
    (squareLineJacobian l u).IsDerivativeOf
      (squareChordTangentRelaxation (0 : ℝ)) l u := by -- --- PROOF ---
  -- the line over the reals
  have hs : ∀ l u : ℝ, (squareChordTangentRelaxation (0 : ℝ)).slope l u = l + u := fun _ _ => rfl
  have ho : ∀ l u : ℝ, (squareChordTangentRelaxation (0 : ℝ)).offset l u =
      -(l * u + ((l + u) / 2) ^ 2) / 2 := fun l u => by
    simp only [squareChordTangentRelaxation, step_squareChordSumUp, half, neg,
      addUp, mulUp]
    ring
  have he : ∀ l u : ℝ, (squareChordTangentRelaxation (0 : ℝ)).error l u = (u - l) ^ 2 / 8 :=
    fun l u => by
      simp only [squareChordTangentRelaxation, step_squareChordSumUp, step_squareChordSumDown,
        half, neg, addUp, mulUp, subUp, addDown, mulDown, one, maximum, absolute]
      ring
  intro a b a' b' t hal hbu ha hb
  subst hal hbu
  -- the three derivatives
  simp only [hs, ho, he, squareLineJacobian]
  refine ⟨(ha.fun_add hb).congr_deriv (by ring), ?_, ?_⟩
  · refine (((ha.fun_mul hb).fun_add (((ha.fun_add hb).div_const 2).fun_pow 2)).fun_neg.div_const
      2).congr_deriv ?_
    push_cast; ring
  · refine (((hb.fun_sub ha).fun_pow 2).div_const 8).congr_deriv ?_
    push_cast; ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

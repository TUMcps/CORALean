module

public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Layers.Operations.SquareLineJacobian
public import CORALean.NN.Operations.SquareLineJacobianFloat
public import CORALean.NN.Theorems.Basic

@[expose] public section

/-!
# The brackets hold the derivatives of the square's line

`squareLineJacobianFloat` holds `squareLineJacobian` of the bounds, for all floats.

## Inputs
* `l` – the lower bound
* `u` – the upper bound

## Hypotheses
* none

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem squareLineJacobianFloat_outer (l u : 𝕋) : -- --- CONCL ---
    (squareLineJacobianFloat l u).Holds
      (squareLineJacobian (toReal l) (toReal u)) := by -- --- PROOF ---
  have hl := Bracket.holds_point l
  have hu := Bracket.holds_point u
  have hm := (hl.add hu).half
  have hq := (hu.sub hl).half.half
  have he : (toReal u - toReal l) / 2 / 2 = (toReal u - toReal l) / 4 := by ring
  rw [he] at hq
  exact ⟨Bracket.holds_one, Bracket.holds_one, (hu.add hm).half.neg, (hl.add hm).half.neg,
    hq.neg, hq⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

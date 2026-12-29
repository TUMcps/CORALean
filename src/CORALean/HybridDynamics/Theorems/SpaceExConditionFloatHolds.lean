module

public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.ExprFloatEval
public import CORALean.Global.SpaceExConditionFloat
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The condition of a relation holds where the relation does

The condition `f ≤ 0`, `f < 0` or `f = 0` that `SpaceEx.conditionFloat` makes of a relation holds
at exactly the points at which the relation holds between the values of its two sides. The function
`f` is built by CORA.cpp's constructors, which fold constants only where the result is exact.

## Inputs
* `cmp` – how the sides compare
* `lhs` – left side
* `rhs` – right side
* `env` – value of every variable

## Hypotheses
* none

## Conclusion
* the condition holds iff the relation does
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpaceEx.conditionFloat_holds [ToRat 𝕋] (cmp : SpaceEx.Compare) (lhs rhs : ExprData 𝕋)
    (env : ℕ → ℝ) : -- --- CONCL ---
    (SpaceEx.conditionFloat cmp lhs rhs).Holds env ↔
      cmp.Holds (lhs.eval env) (rhs.eval env) := by -- --- PROOF ---
  cases cmp <;>
    simp only [SpaceEx.conditionFloat, SpaceEx.Condition.Holds, SpaceEx.Compare.Holds,
      Bool.false_eq_true, ↓reduceIte, ExprData.eval_minusFloat, ExprData.eval, toReal_neg,
      toReal_one, sub_nonpos, sub_neg, sub_eq_zero, ge_iff_le, gt_iff_lt] <;>
    norm_num

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

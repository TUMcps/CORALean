module

public import CORALean.Global.ExprData
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Where an elementary function has a derivative

The points where the function of a name is differentiable, its derivative the one that
`ExprData.diffFloat` writes: the tangent off its poles, the logarithm away from `0`, the arcsine
and arccosine away from `±1`, the area hyperbolic cosine above `1` and tangent inside `(-1, 1)`,
the others everywhere.

## Inputs
* none

## Output
* the condition on the argument
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Where the function of the name is differentiable. -/
def ExprFn.IsRegularAt : ExprFn → ℝ → Prop
  | .tan, x => Real.cos x ≠ 0
  | .log, x => x ≠ 0
  | .asin, x | .acos, x => x ≠ -1 ∧ x ≠ 1
  | .acosh, x => 1 < x
  | .atanh, x => -1 < x ∧ x < 1
  | _, _ => True

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

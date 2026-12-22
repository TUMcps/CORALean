module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# Where a tree's real value is smooth

The points at which every operation of a tree has a derivative: a divisor and the base of a negative
power not zero, an argument of `sqrt` and `log` positive, one of `tan` no pole. The points are an
open set, on which `DynExpr.diff` is the derivative (`hasDerivAt_eval_line`). Two conditions do not
depend on the point: the variables are the system's, and the coefficients `diff` writes (`2` for
`sqrt`, `|k|` for a power) are stored exactly.

## Inputs
* `x` – state value
* `u` – input value

## Output
* the proposition that every operation of the tree is smooth at `(x, u)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every operation is smooth at `(x, u)`, and `diff` stores its coefficients exactly. -/
def DynExpr.IsRegularAt (x : Vec ℝ n) (u : Vec ℝ m) : DynExpr 𝕋 → Prop
  | .zero | .one | .const _ => True
  | .x i => i < n
  | .u j => j < m
  | .add a b | .sub a b | .mul a b => IsRegularAt x u a ∧ IsRegularAt x u b
  | .div a b => IsRegularAt x u a ∧ IsRegularAt x u b ∧ b.eval x u ≠ 0
  | .neg a | .sin a | .cos a | .exp a | .atan a => IsRegularAt x u a
  | .sqrt a => IsRegularAt x u a ∧ 0 < a.eval x u ∧ toReal (nsmulUp 2 (FloatOps.one : 𝕋)) = 2
  | .log a => IsRegularAt x u a ∧ 0 < a.eval x u
  | .tan a => IsRegularAt x u a ∧ Real.cos (a.eval x u) ≠ 0
  | .pow a k => IsRegularAt x u a ∧ (0 ≤ k ∨ a.eval x u ≠ 0)
      ∧ toReal (nsmulUp k.natAbs (FloatOps.one : 𝕋)) = k.natAbs

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.ExprEval
public import CORALean.Global.ExprFnIsRegularAt

@[expose] public section

/-!
# Where an expression has a derivative

`ExprData.IsRegularAt env f`: at the variables `env` every node of `f` is differentiable in its
operands' values. The conditions are those of CORA's domain: no divisor `0`, no pole of the tangent,
a logarithm away from `0`, an arcsine or arccosine away from `±1`, an area hyperbolic cosine above
`1` and tangent inside `(-1, 1)`, a negative power away from `0`, a real power away from `0`
unless its exponent is above `1`.

## Inputs
* `env` – value of every variable

## Output
* the condition on the expression
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Where every node of the expression is differentiable. -/
def ExprData.IsRegularAt (env : ℕ → ℝ) : ExprData 𝕋 → Prop
  | .const _ | .var _ => True
  | .add a b | .sub a b | .mul a b => a.IsRegularAt env ∧ b.IsRegularAt env
  | .div a b => a.IsRegularAt env ∧ b.IsRegularAt env ∧ b.eval env ≠ 0
  | .neg a => a.IsRegularAt env
  | .pow a n => a.IsRegularAt env ∧ (a.eval env ≠ 0 ∨ 0 ≤ n)
  | .rpow a p => a.IsRegularAt env ∧ (a.eval env ≠ 0 ∨ 1 < toReal p)
  | .fn f a => a.IsRegularAt env ∧ f.IsRegularAt (a.eval env)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

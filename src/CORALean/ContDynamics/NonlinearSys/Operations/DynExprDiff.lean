module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The oracle's derivative of a dynamics tree

The derivative of the tree `e` by the variable `v`, symbolically: `x_i` is variable `i`, `u_j`
variable `n + j`; the sum and product rules, the quotient rule and the chain rule. The result is
simplified while it is built, each rewrite keeping the real value at every point: a zero summand,
factor or numerator and a one factor dropped, the negation of zero a zero, `a^0` a one and `a^1`
the base `a`. The quotient rule is `(a' - (a / b) b') / b`, not `(a' b - a b') / b²`: the divisor
occurs once per term, so the box of the derivative is tighter (`b' = 0` gives `a' / b`), and no
power of the divisor is formed. The integer power's coefficient is the integer as a scalar,
`nsmulUp`, exact for a small integer.

## Inputs
* `n` – the number of states, where the inputs' numbers start
* `v` – the variable, the inputs numbered after the states

## Output
* the derivative's tree
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]

namespace DynExprDiff


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `a + b`, a zero summand dropped. -/
@[step_of DynExpr.diff]
def step_add : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | .zero, b => b
  | a, .zero => a
  | a, b => .add a b

/-- `-a`, the negation of zero a zero. -/
@[step_of DynExpr.diff]
def step_neg : DynExpr 𝕋 → DynExpr 𝕋
  | .zero => .zero
  | a => .neg a

/-- `a - b`, a zero operand dropped. -/
@[step_of DynExpr.diff]
def step_sub : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | a, .zero => a
  | .zero, b => step_neg b
  | a, b => .sub a b

/-- `a * b`, a zero factor a zero, a one factor dropped. -/
@[step_of DynExpr.diff]
def step_mul : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | a, b => .mul a b

/-- `a / b`, a zero numerator a zero. -/
@[step_of DynExpr.diff]
def step_div : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | .zero, _ => .zero
  | a, b => .div a b

/-- `a^k`, `a^0` a one and `a^1` the base. -/
@[step_of DynExpr.diff]
def step_pow (a : DynExpr 𝕋) (k : Int) : DynExpr 𝕋 :=
  if k = 0 then .one else if k = 1 then a else .pow a k

end DynExprDiff

open DynExprDiff


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The derivative of the tree `e` by the variable `v`: `x_i` is variable `i`, `u_j` variable
`n + j`. -/
def DynExpr.diff (n v : Nat) : DynExpr 𝕋 → DynExpr 𝕋
  | .zero | .one | .const _ => .zero
  | .x i => if i = v then .one else .zero
  | .u j => if n + j = v then .one else .zero
  | .add a b => step_add (diff n v a) (diff n v b)
  | .sub a b => step_sub (diff n v a) (diff n v b)
  | .mul a b => step_add (step_mul (diff n v a) b) (step_mul a (diff n v b))
  -- `(a' - (a / b) b') / b`
  | .div a b => step_div (step_sub (diff n v a) (step_mul (.div a b) (diff n v b))) b
  | .neg a => step_neg (diff n v a)
  | .sin a => step_mul (.cos a) (diff n v a)
  | .cos a => step_neg (step_mul (.sin a) (diff n v a))
  | .exp a => step_mul (.exp a) (diff n v a)
  | .sqrt a => step_div (diff n v a) (.mul (.const (nsmulUp 2 FloatOps.one)) (.sqrt a))
  | .log a => step_div (diff n v a) a
  | .tan a => step_mul (.add .one (.pow (.tan a) 2)) (diff n v a)
  | .atan a => step_div (diff n v a) (.add .one (.pow a 2))
  | .pow a k =>
    -- `k a^(k-1) a'`, the coefficient the integer `k` as a float (exact for small `k`)
    let c : 𝕋 := if 0 ≤ k then nsmulUp k.toNat FloatOps.one
      else FloatOps.neg (nsmulUp (-k).toNat FloatOps.one)
    if k = 0 then .zero
    else if k = 1 then diff n v a
    else step_mul (step_mul (.const c) (step_pow a (k - 1))) (diff n v a)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

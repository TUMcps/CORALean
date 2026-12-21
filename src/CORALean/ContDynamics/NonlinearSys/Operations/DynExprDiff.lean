module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The oracle's derivative of a dynamics tree

The derivative of the tree `e` by the variable `v`, symbolically: `x_i` is variable `i`, `u_j`
variable `n + j`; the sum, product and quotient rules and the chain rule, a zero summand or factor
dropped and a one factor dropped. The integer power's coefficient is the integer as a scalar,
`nsmulUp`, exact for a small integer.

## Inputs
* `n` – the number of states, where the inputs' numbers start
* `v` – the variable, the inputs numbered after the states

## Output
* the derivative's tree
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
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

/-- `a - b`, a zero operand dropped. -/
@[step_of DynExpr.diff]
def step_sub : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | a, .zero => a
  | .zero, b => .neg b
  | a, b => .sub a b

/-- `a * b`, a zero factor a zero, a one factor dropped. -/
@[step_of DynExpr.diff]
def step_mul : DynExpr 𝕋 → DynExpr 𝕋 → DynExpr 𝕋
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | a, b => .mul a b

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
  | .div a b => .div (step_sub (step_mul (diff n v a) b) (step_mul a (diff n v b))) (.pow b 2)
  | .neg a => .neg (diff n v a)
  | .sin a => step_mul (.cos a) (diff n v a)
  | .cos a => .neg (step_mul (.sin a) (diff n v a))
  | .exp a => step_mul (.exp a) (diff n v a)
  | .sqrt a => .div (diff n v a) (.mul (.const (nsmulUp 2 FloatOps.one)) (.sqrt a))
  | .log a => .div (diff n v a) a
  | .tan a => step_mul (.add .one (.pow (.tan a) 2)) (diff n v a)
  | .atan a => .div (diff n v a) (.add .one (.pow a 2))
  | .pow a k =>
    -- `k a^(k-1) a'`, the coefficient the integer `k` as a float (exact for small `k`)
    let c : 𝕋 := if 0 ≤ k then nsmulUp k.toNat FloatOps.one
      else FloatOps.neg (nsmulUp (-k).toNat FloatOps.one)
    if k = 0 then .zero else step_mul (step_mul (.const c) (.pow a (k - 1))) (diff n v a)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

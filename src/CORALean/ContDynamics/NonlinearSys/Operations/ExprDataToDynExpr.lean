module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.ExprData
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# A symbolic expression as a tree of the dynamics

CORA.cpp's `Expr` over the variables `x_1, ..., x_n, u_1, ...` as the tree that the certified
domain check of the nonlinear reach reads (`DynExpr.isRegularCheck`).

## Inputs
* `n` – number of states

## Output
* the tree of an expression, `none` for an operation that `DynExpr` has not: the inverse functions
  but `atan`, the hyperbolic ones, a real power other than the square root
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋] [Float.ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ExprData.toDynExpr (n : ℕ) : ExprData 𝕋 → Option (DynExpr 𝕋)
  | .const v => some (.const v)
  | .var i => some (if i < n then .x i else .u (i - n))
  | .add a b => return .add (← a.toDynExpr n) (← b.toDynExpr n)
  | .sub a b => return .sub (← a.toDynExpr n) (← b.toDynExpr n)
  | .mul a b => return .mul (← a.toDynExpr n) (← b.toDynExpr n)
  | .div a b => return .div (← a.toDynExpr n) (← b.toDynExpr n)
  | .neg a => return .neg (← a.toDynExpr n)
  | .pow a k => return .pow (← a.toDynExpr n) k
  | .rpow a p => if Float.ToRat.toRat p = 1 / 2 then return .sqrt (← a.toDynExpr n) else none
  | .fn .sin a => return .sin (← a.toDynExpr n)
  | .fn .cos a => return .cos (← a.toDynExpr n)
  | .fn .tan a => return .tan (← a.toDynExpr n)
  | .fn .exp a => return .exp (← a.toDynExpr n)
  | .fn .log a => return .log (← a.toDynExpr n)
  | .fn .atan a => return .atan (← a.toDynExpr n)
  | .fn _ _ => none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

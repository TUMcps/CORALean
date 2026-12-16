module

@[expose] public section

/-!
# A symbolic expression of the state

CORA.cpp's `Expr` (`global/expr/`) as data (`ExprData`): a tree of constants, variables, the
four operations, the negation, the integer power (`pow`), the real power (`rpow`) and the
elementary functions of one operand (`ExprFn`). The constructors of CORA.cpp that fold
constants are in `ExprFloat.lean`.
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The elementary functions of one operand, in the order of CORA.cpp's `ExprOp`. -/
inductive ExprFn where
  | sin | cos | tan | exp | log | asin | acos | atan
  | sinh | cosh | tanh | asinh | acosh | atanh
  deriving DecidableEq, Repr

/-- CORA.cpp's name of the function. -/
def ExprFn.name : ExprFn → String
  | .sin => "sin" | .cos => "cos" | .tan => "tan" | .exp => "exp" | .log => "log"
  | .asin => "asin" | .acos => "acos" | .atan => "atan"
  | .sinh => "sinh" | .cosh => "cosh" | .tanh => "tanh"
  | .asinh => "asinh" | .acosh => "acosh" | .atanh => "atanh"

/-- Every function, for a lookup by name. -/
def ExprFn.all : List ExprFn :=
  [.sin, .cos, .tan, .exp, .log, .asin, .acos, .atan, .sinh, .cosh, .tanh, .asinh, .acosh, .atanh]

/-- A symbolic expression: a node of CORA.cpp's `Expr` with its operands. -/
inductive ExprData (𝕋 : Type) where
  /-- The constant `v`. -/
  | const (v : 𝕋)
  /-- The variable `i`, numbered from 0. -/
  | var (i : Nat)
  /-- The sum, the difference, the product and the quotient. -/
  | add (a b : ExprData 𝕋)
  | sub (a b : ExprData 𝕋)
  | mul (a b : ExprData 𝕋)
  | div (a b : ExprData 𝕋)
  /-- The negation. -/
  | neg (a : ExprData 𝕋)
  /-- The power by the integer `n`. -/
  | pow (a : ExprData 𝕋) (n : Int)
  /-- The power by the real `p`. -/
  | rpow (a : ExprData 𝕋) (p : 𝕋)
  /-- An elementary function of the operand. -/
  | fn (f : ExprFn) (a : ExprData 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

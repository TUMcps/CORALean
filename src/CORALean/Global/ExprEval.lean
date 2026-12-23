module

public import CORALean.Global.ExprData
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The real value of an expression

What an `ExprData` denotes: its value where the variable `i` is `env i`, each node the real
operation of its operands' values, read as Lean reads them where the operation has no value (a
quotient by `0` is `0`, the logarithm of `0` is `0`). `ExprFn.eval` is the function of a name.

## Inputs
* none

## Output
* the value of the expression
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The real function of the name. -/
noncomputable def ExprFn.eval : ExprFn → ℝ → ℝ
  | .sin => Real.sin | .cos => Real.cos | .tan => Real.tan | .exp => Real.exp | .log => Real.log
  | .asin => Real.arcsin | .acos => Real.arccos | .atan => Real.arctan
  | .sinh => Real.sinh | .cosh => Real.cosh | .tanh => Real.tanh
  | .asinh => Real.arsinh | .acosh => Real.arcosh | .atanh => Real.artanh

/-- The value of the expression at the variables `env`. -/
noncomputable def ExprData.eval (env : ℕ → ℝ) : ExprData 𝕋 → ℝ
  | .const v => toReal v
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => a.eval env / b.eval env
  | .neg a => -a.eval env
  | .pow a n => a.eval env ^ n
  | .rpow a p => a.eval env ^ toReal p
  | .fn f a => f.eval (a.eval env)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

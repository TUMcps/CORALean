module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The real value of a dynamics tree

What the tree denotes: its value at the real state `x` and input `u`, each node the real
operation of its operands' values, read as Lean reads them where the operation has no value (a
quotient by `0` is `0`, the root of a negative number `0`, `log 0 = 0`); a variable the state or
the input does not have is `0`, as in the box evaluation. The field a request's trees denote is
this value per component, the real system the oracle's model (`dynModelFloat`) is about.

## Inputs
* `x` – the real state the states of the tree read
* `u` – the real input the inputs of the tree read

## Output
* the value of the tree
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The value of the tree at the state `x` and the input `u`. -/
noncomputable def DynExpr.eval (x : Vec ℝ n) (u : Vec ℝ m) : DynExpr 𝕋 → ℝ
  | .zero => 0
  | .one => 1
  | .const c => toReal c
  | .x i => if h : i < n then x ⟨i, h⟩ else 0
  | .u j => if h : j < m then u ⟨j, h⟩ else 0
  | .add a b => eval x u a + eval x u b
  | .sub a b => eval x u a - eval x u b
  | .mul a b => eval x u a * eval x u b
  | .div a b => eval x u a / eval x u b
  | .neg a => -eval x u a
  | .sin a => Real.sin (eval x u a)
  | .cos a => Real.cos (eval x u a)
  | .exp a => Real.exp (eval x u a)
  | .sqrt a => Real.sqrt (eval x u a)
  | .log a => Real.log (eval x u a)
  | .tan a => Real.tan (eval x u a)
  | .atan a => Real.arctan (eval x u a)
  | .pow a k => if 0 ≤ k then eval x u a ^ k.toNat else (eval x u a ^ (-k).toNat)⁻¹

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

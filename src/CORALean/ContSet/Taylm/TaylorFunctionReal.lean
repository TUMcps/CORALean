module

public import CORALean.ContSet.Taylm.Float.Definitions.TaylorFunction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The real function of a tag

What `Taylm.elemLagrange` encloses at the tag `f`. It is not computable since Mathlib's elementary
functions are not.

## Inputs
* none

## Output
* the function on the reals
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The function a tag names; not computable since Mathlib's elementary functions are not. -/
noncomputable def Taylm.TaylorFunction.real : Taylm.TaylorFunction → ℝ → ℝ
  | .sin => Real.sin
  | .cos => Real.cos
  | .tan => Real.tan
  | .exp => Real.exp
  | .log => Real.log
  | .asin => Real.arcsin
  | .acos => Real.arccos
  | .atan => Real.arctan
  | .sinh => Real.sinh
  | .cosh => Real.cosh
  | .tanh => Real.tanh
  | .sqrt => Real.sqrt
  | .inverse => fun x => x⁻¹

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

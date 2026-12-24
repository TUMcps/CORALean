module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.HybridDynamics.Definitions.NonlinearReset

@[expose] public section

/-!
# A nonlinear reset given by expression trees

CORA's `nonlinearReset(f)` takes a function handle; here every coordinate of the reset is a tree of
the state and the input (`DynExpr`), and the reset is the function of their values over ℝ.

## Inputs
* `f` – trees of the coordinates

## Output
* reset of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The reset whose coordinates are the values of the trees, not computable since these are
real numbers. -/
noncomputable def NonlinearReset.ofDynExpr (f : Fin q → DynExpr 𝕋) : NonlinearReset n m q where
  f x u i := (f i).eval x u

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

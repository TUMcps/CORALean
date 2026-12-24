module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval
public import CORALean.ContDynamics.NonlinearSysDT.NonlinearSysDT

@[expose] public section

/-!
# A discrete-time nonlinear system given by trees

The field and the output equation are the values of expression trees over ℝ.

## Inputs
* `f` – trees of the field
* `g` – trees of the output
* `dt` – sampling time

## Output
* system of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m r : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The system whose field and output are the values of the trees, not computable since these are
real numbers. -/
noncomputable def NonlinearSysDT.ofDynExpr (f : Fin n → DynExpr 𝕋) (g : Fin r → DynExpr 𝕋)
    (dt : ℝ) : NonlinearSysDT n m where
  f x u i := (f i).eval x u
  q := r
  g x u i := (g i).eval x u
  dt := dt

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

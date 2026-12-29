module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat

@[expose] public section

/-!
# The Jacobians of a nonlinear reset given by trees

The derivatives of the trees of a reset `f` by all of its variables, the states first and the inputs
after them (the columns below `n` are `df/dx`, the others `df/du`), each enclosed over a box of
states and inputs.

## Inputs
* `p` – order of the enclosures of the elementary functions
* `f` – trees of the reset, one per post-jump state
* `X` – box of the states
* `U` – box of the inputs

## Output
* the boxes of the Jacobian, one row per post-jump state
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The enclosure of the derivative of the `i`-th tree by the `v`-th variable. -/
def NonlinearReset.jacobianFloat (p : ℕ) (f : Fin q → DynExpr 𝕋) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) : Fin q → Fin (n + m) → Interval (Vec 𝕋 1) :=
  fun i v => ((f i).diff n v).encloseFloat p X U

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The step of the window of a nonlinear ARX model as trees

CORA.cpp's `NonlinearARX::nonlinear_sys_dt`: the state is the window of the last `p` outputs, the
oldest first, and the input `u(k), …, u(k+p)`. Every output moves one block up and the trees of the
next output fill the last block.

## Inputs
* `f` – trees of the next output
* `s` – coordinate of the window

## Output
* tree of the coordinate after the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} {q p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The step of the window of the last `p` outputs, the oldest first: every output moves one block
up, and the trees `f` of the next output fill the last block. -/
def NonlinearARX.windowTrees (f : Fin q → DynExpr 𝕋) (s : Fin (p * q)) : DynExpr 𝕋 :=
  if (finProdFinEquiv.symm s).1.val + 1 < p then .x (s + q) else f (finProdFinEquiv.symm s).2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

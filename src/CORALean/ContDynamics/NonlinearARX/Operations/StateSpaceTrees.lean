module

public import CORALean.ContDynamics.NonlinearARX.Operations.WindowTrees
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSubst

@[expose] public section

/-!
# The state-space form of a nonlinear ARX model with the past inputs as states

CORA.cpp's form for `nonlinearARX/reach`: the state is the window of the last `p` outputs and the
window of the last `p` inputs, both oldest first, the input that of the step. So an input keeps its
value over the `p + 1` steps that read it, which the form of `windowTrees`, whose input is a window
of its own, loses for sets.

## Inputs
* `m` – number of inputs
* `f` – the trees of the next output over the window and the inputs `u(k-p), …, u(k)`

## Output
* the tree of the state after the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type} {q p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The step of the window of the outputs, then that of the window of the inputs, whose last block
is the input of the step. -/
def NonlinearARX.stateSpaceTrees (m : ℕ) (f : Fin q → DynExpr 𝕋) :
    Fin (p * q + p * m) → DynExpr 𝕋 :=
  -- the inputs of the past are the states after the window of the outputs
  let past := fun j => if j < p * m then DynExpr.x (p * q + j) else DynExpr.u (j - p * m)
  Fin.addCases
    (fun r => (NonlinearARX.windowTrees (p := p) f r).subst
      (fun i => if i < p * q then .x i else .zero) past)
    fun j => past (j.val + m)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

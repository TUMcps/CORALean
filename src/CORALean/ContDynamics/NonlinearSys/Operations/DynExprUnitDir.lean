module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# The unit direction of a stacked variable

The variable `v` of `z = (x, u)`, the `n` states and then the `m` inputs, as a direction of the
space of the pairs: `1` in its coordinate, `0` elsewhere.

## Inputs
* `v` – index of the variable

## Output
* the direction, a state and an input part
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(eᵥ, 0)` for a state, `(0, e_{v-n})` for an input. -/
def DynExpr.unitDir (v : Fin (n + m)) : Vec ℝ n × Vec ℝ m :=
  (fun j => if Fin.castAdd m j = v then 1 else 0, fun j => if Fin.natAdd n j = v then 1 else 0)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.HybridDynamics.Definitions.NonlinearResetFloatModel

@[expose] public section

/-!
# The interval extension of a reset given by trees

The float model of `NonlinearReset.ofDynExpr`: the box of each tree over the boxes of the state and
the input (`DynExpr.encloseFloat`). It encloses the reset where the trees are total
(`ofDynExpr_encloses`).

## Inputs
* `p` – tuning of the interval functions
* `f` – trees of the coordinates

## Output
* float reset model of the trees
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n m q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The boxes of the trees, coordinate by coordinate. -/
def NonlinearReset.FloatModel.ofDynExpr (p : ℕ) (f : Fin q → DynExpr 𝕋) :
    NonlinearReset.FloatModel 𝕋 n m q where
  f X U := ⟨fun i => ((f i).encloseFloat p X U).inf 0, fun i => ((f i).encloseFloat p X U).sup 0⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

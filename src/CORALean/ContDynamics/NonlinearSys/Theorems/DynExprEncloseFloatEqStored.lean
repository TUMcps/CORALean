module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The boxes of a dynamics tree are the ones its implementation stores

`step_encloseFloatStored` differs from `DynExpr.encloseFloat` only by `materialise`, the identity
(`Interval.materialise_eq`), so the two agree by induction on the tree; the compiler is told to
run the stored one, which costs one interval operation per node.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the range of a tree equals the stored range
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

@[csimp] theorem DynExpr.encloseFloat_eq_stored :
    @DynExpr.encloseFloat = @DynExpr.step_encloseFloatStored := by
  funext 𝕋 _ n m p X U e
  induction e <;>
    simp only [DynExpr.encloseFloat, DynExpr.step_encloseFloatStored, Interval.materialise_eq, *]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

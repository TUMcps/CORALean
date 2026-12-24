module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# Trees certified smooth on a pair of boxes

`DynExpr.isRegularCheck` of every tree and of every first derivative tree.

## Inputs
* `p` – tuning of the interval functions
* `f` – trees
* `X` – state box
* `U` – input box

## Output
* true if every operation is certified smooth on the boxes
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

/-- Whether every tree and every derivative tree is certified smooth on the boxes. -/
def NonlinearSysDT.isRegularOn [ToRat 𝕋] (p : ℕ) (f : Fin r → DynExpr 𝕋)
    (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : Bool :=
  let X := X.materialise; let U := U.materialise
  (List.finRange r).all fun i => (f i).isRegularCheck p X U
    && (List.finRange (n + m)).all fun v => ((f i).diff n v).isRegularCheck p X U

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

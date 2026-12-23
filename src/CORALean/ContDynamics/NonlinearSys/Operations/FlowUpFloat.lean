module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `NonlinearSys.flowUpFloat`: the largest growth of a function along a flow

An upper bound of `d/dt e(x(t)) = ∑ⱼ ∂e/∂xⱼ fⱼ(x, u)` over boxes of states and inputs: the range of
every derivative tree of `e` times that of the component of the flow, summed with the sum rounded
up. None unless all trees are certified smooth on the boxes.

## Inputs
* `p` – tuning of the elementary functions
* `f` – trees of the flow
* `e` – tree of the function of the state
* `X` – box of the states
* `U` – box of the inputs

## Output
* the bound, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- An upper bound of `∑ⱼ ∂e/∂xⱼ fⱼ` on `X × U`. -/
def NonlinearSys.flowUpFloat (p : ℕ) (f : Fin n → DynExpr 𝕋) (e : DynExpr 𝕋)
    (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) : Option 𝕋 :=
  let X := X.materialise; let U := U.materialise
  let O : Interval (Vec 𝕋 0) := Interval.point Fin.elim0           -- `e` has no input
  if e.isRegularCheck p X O && (List.finRange n).all fun j =>
      (e.diff n j).isRegularCheck p X O && (f j).isRegularCheck p X U then
    some (sumUp fun j : Fin n => (Interval.times ((e.diff n j).encloseFloat p X O).materialise
      ((f j).encloseFloat p X U).materialise).sup 0)
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

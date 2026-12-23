module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck

@[expose] public section

/-!
# `DynExpr.thirdEncloseFloat`, the range of a third derivative over a box

CORA's `thirdOrderTensor` of one entry: the tree derived by the variables `j`, `k`, `l` of the
stacked `(x, u)`, its range over the box. The range is returned only if the tree and its three
derivatives pass `DynExpr.isRegularCheck` on the box, which the enclosure needs.

## Inputs
* `p` – the tuning of the elementary functions
* `X` – box of the state
* `U` – box of the input
* `e` – the tree
* `j` – first variable
* `k` – second variable
* `l` – third variable

## Output
* the range; none if a tree is not smooth on the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The range of `∂³e / ∂zⱼ ∂zₖ ∂zₗ`, `z = (x, u)`, over `X × U`. -/
def DynExpr.thirdEncloseFloat (p : ℕ) (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m))
    (e : DynExpr 𝕋) (j k l : ℕ) : Option (Interval (Vec 𝕋 1)) :=
  let e1 := e.diff n j
  let e2 := e1.diff n k
  let e3 := e2.diff n l
  -- every tree smooth on the box
  if [e, e1, e2, e3].all (DynExpr.isRegularCheck p X U) then some (e3.encloseFloat p X U) else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

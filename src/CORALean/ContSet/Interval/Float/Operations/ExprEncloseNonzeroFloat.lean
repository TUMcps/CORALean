module

public import CORALean.ContSet.Interval.Float.Operations.ExprEncloseFloat

@[expose] public section

/-!
# CORA.cpp's ranges of the nonzero expressions of a list

`Expr::enclose_nonzero`: the range of each expression over the box (`encloseFloat`), none for an
expression that is the constant 0, which is not enclosed.

## Inputs
* `es` – the expressions
* `X` – the ranges of the variables

## Output
* per expression its range or none, or the error CORA.cpp raises
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Expr::enclose_nonzero` over the box `X`: the range of each expression, none for the constant
0 (which is not enclosed). -/
def _root_.CORALean.ExprData.encloseNonzeroFloat (es : Array (ExprData 𝕋)) (X : Array (𝕋 × 𝕋)) :
    Except String (Array (Option (𝕋 × 𝕋))) :=
  es.mapM fun e => if ExprData.isZeroFloat e then pure none else some <$> e.encloseFloat X

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

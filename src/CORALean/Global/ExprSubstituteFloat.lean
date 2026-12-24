module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# `ExprData.substituteFloat`: CORA.cpp's `tensor::substitute`

The expression with variable `i` replaced by `values[i]`, rebuilt bottom-up through CORA.cpp's
constructors (`ExprFloat.lean`), so the constants fold again: a constant stays, a variable becomes
its value, every operation is applied to its substituted operands. CORA.cpp substitutes a node
shared by several expressions once; the trees are the same. A variable without a value raises
`dimension_mismatch`, and a division by a constant `0` raises as the constructor does. The value
is that of the composition (`ExprData.eval_substituteFloat`).

## Inputs
* `values` – the expression of each variable

## Output
* the map from an expression to its substitution, or the error CORA.cpp raises
-/

-- Authors:       Claude Opus 5.5
-- Written:       17-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ExprData.substituteFloat (values : List (ExprData 𝕋)) :
    ExprData 𝕋 → Except String (ExprData 𝕋)
  | .const v => pure (.const v)
  | .var i => match values[i]? with
    | some e => pure e
    | none => throw s!"dimension_mismatch: variable {i} has no value ({values.length} given)"
  | .add a b => do
    pure (ExprData.plusFloat (← substituteFloat values a) (← substituteFloat values b))
  | .sub a b => do
    pure (ExprData.minusFloat (← substituteFloat values a) (← substituteFloat values b))
  | .mul a b => do
    pure (ExprData.timesFloat (← substituteFloat values a) (← substituteFloat values b))
  | .div a b => do ExprData.rdivideFloat (← substituteFloat values a) (← substituteFloat values b)
  | .neg a => do pure (ExprData.negFloat (← substituteFloat values a))
  | .pow a n => do pure ((← substituteFloat values a).powIntFloat n)
  | .rpow a p => do pure ((← substituteFloat values a).powRealFloat p)
  | .fn f a => do pure (.fn f (← substituteFloat values a))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

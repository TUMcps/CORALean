module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# The weighted sum of the coordinates as an expression

CORA.cpp's `addedTermsHessian` differentiates `Σᵢ λᵢ fᵢ`, built as `0 + λ₀ f₀ + …` through the
expression constructors, the weights being the variables `first, first + 1, …`.

## Inputs
* `first` – variable of the first weight
* `f` – expression of every coordinate

## Output
* the expression of the weighted sum
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The coordinates weighted by the variables `first, first + 1, …`. -/
def PolyZonotope.weightedExpr (first : ℕ) (f : Fin n → ExprData 𝕋) : ExprData 𝕋 :=
  (List.finRange n).foldl (fun g i => g.plusFloat ((ExprData.var (first + i.val)).timesFloat (f i)))
    (.const zero)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

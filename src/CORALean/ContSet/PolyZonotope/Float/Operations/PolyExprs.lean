module

public import CORALean.Global.ExprFloat

@[expose] public section

/-!
# The polynomial of a polynomial zonotope as expressions

CORA.cpp's `jacobianHandle`, `hessianHandle` and `addedTermsHessian` write every coordinate as
`cᵢ + Σⱼ Gᵢⱼ Πₖ xₖ^Eₖⱼ`, the entries `|Gᵢⱼ| ≤ tol` left out, through the expression
constructors, which the handles differentiate. The variables of the factors are `var`.

## Inputs
* `c` – center
* `G` – generators
* `E` – exponents
* `var` – variable of every factor
* `tol` – entries up to `tol` are left out
* `i` – coordinate

## Output
* the expression of the coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n p h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Coordinate `i` of the polynomial. -/
def PolyZonotope.coordinateExpr (c : Vec 𝕋 n) (G : Fin h → Vec 𝕋 n) (E : Fin p → Fin h → ℕ)
    (var : Fin p → ℕ) (tol : 𝕋) (i : Fin n) : ExprData 𝕋 :=
  (List.finRange h).foldl (fun f j =>
    -- the monomial of the generator, factor by factor
    let m := (List.finRange p).foldl (fun m k => if 0 < E k j then
      m.timesFloat ((ExprData.var (var k)).powIntFloat (E k j)) else m) (.const one)
    if ltStrict tol (absolute (G j i)) then f.plusFloat ((ExprData.const (G j i)).timesFloat m)
    else f) (.const (c i))


end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

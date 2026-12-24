module

public import CORALean.Global.Tensor
public import CORALean.ContSet.Zonotope.Float.Operations.TripleTerms
public import CORALean.Global.Float.ListSum
public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.ContSet.Zonotope.Real.Operations.TensorLists

@[expose] public section

/-!
# `Zonotope.tensorHUp`

`Zonotope.tensorHDown` rounded up, for the gap that the box is charged.

## Inputs
* `M` – third-order tensor
* `Z` – zonotope
* `L` – permutation lists

## Output
* tensor generator columns, rounded up
-/

-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.tensorHUp (M : Tensor3 𝕋 n) (Z : Zonotope (Vec 𝕋 n))
    (L : Real.Zonotope.TensorLists Z.h) : Fin n → Fin L.C → 𝕋 :=
  fun iDim cInd =>
    sumUp fun p : Fin L.P =>
      if L.map p = cInd then
        listSumUp ((Zonotope.tripleTerms M (Z.G (L.perm p 0)) (Z.G (L.perm p 1))
          (Z.G (L.perm p 2)) iDim).map (·.sup))
      else zero

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

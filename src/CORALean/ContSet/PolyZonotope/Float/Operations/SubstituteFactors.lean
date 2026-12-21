module

public import CORALean.ContSet.PolyZonotope.Float.Operations.GetSubset

@[expose] public section

/-!
# Factors fixed to values, one after the other

CORA's `resolve` at several factors: `getSubset` at radius zero for each pair of a factor and its
value, in the order given. `getSubset` keeps the factors, so the indices stay; an index that is no
factor is skipped.

## Inputs
* `pZ` – polynomial zonotope
* `L` – pairs of a factor index and its value

## Output
* the set with those factors fixed
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.substituteFactors (pZ : PolyZonotope (Vec 𝕋 n)) (L : List (ℕ × 𝕋)) :
    PolyZonotope (Vec 𝕋 n) :=
  L.foldl (fun R kx => if h : kx.1 < R.p then R.getSubset ⟨kx.1, h⟩ kx.2 zero else R) pZ

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

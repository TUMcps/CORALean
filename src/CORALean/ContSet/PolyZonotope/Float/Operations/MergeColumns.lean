module

public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.PolyZonotope.Float.Operations.FoldConstants
public import CORALean.ContSet.PolyZonotope.Float.Operations.CompactFactors
public import CORALean.ContSet.PolyZonotope.Float.Operations.NonzeroIndepGens

@[expose] public section

/-!
# Equal columns merged and constants folded

The ending of CORA's `getSubset` and `resolve`: the constructor on the columns (zero generators
dropped, equal exponent columns added), then the constant columns into the center; `dropUnused`
then removes the factors no column reads and the zero independent generators.

## Inputs
* `pZ` – polynomial zonotope
* `order` – order of the columns, as of `construct`

## Output
* the set with its columns merged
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

def PolyZonotope.mergeColumns (pZ : PolyZonotope (Vec 𝕋 n))
    (order : ℕ → Array (Array ℕ) → Array ℕ) : PolyZonotope (Vec 𝕋 n) :=
  (pZ.construct order).foldConstants

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

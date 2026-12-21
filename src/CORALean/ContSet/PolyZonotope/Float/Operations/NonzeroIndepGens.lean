module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope

@[expose] public section

/-!
# Independent generators that are zero, dropped

CORA.cpp's constructor drops the independent generators that are zero, which add nothing to the
set.

## Inputs
* `pZ` – polynomial zonotope

## Output
* `pZ` with its nonzero independent generators only, in their order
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

def PolyZonotope.nonzeroIndepGens (pZ : PolyZonotope (Vec 𝕋 n)) : PolyZonotope (Vec 𝕋 n) :=
  let ks : Array (Fin pZ.q) := (Array.ofFn id).filter fun j =>
    !((List.finRange n).all fun i => le (pZ.GI j i) zero && le zero (pZ.GI j i))
  { pZ with q := ks.size, GI := fun j => pZ.GI (ks[j.val]'j.isLt) }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

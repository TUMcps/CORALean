module

public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope

@[expose] public section

/-!
# A polynomial zonotope that is certainly a polytope

CORA.cpp's `is_polytope`: true in one dimension, where the set is an interval, and where no factor
stands in two dependent generators, whose monomials then range over their intervals on their own.
CORA tests the images of the corners instead, which accepts sets that are not convex
(`PolyZonotope.isPolytopeCex_coraAccepts`) and rejects every exponent above one.

## Inputs
* `pZ` – polynomial zonotope

## Output
* `true` only for a polytope; `false` says nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def PolyZonotope.isPolytope (pZ : PolyZonotope (Vec 𝕋 n)) : Bool :=
  (n = 1 : Bool) || (List.finRange pZ.p).all fun k => (List.finRange pZ.h).all fun l =>
    (List.finRange pZ.h).all fun m => (l = m ∨ pZ.E k l = 0 ∨ pZ.E k m = 0 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

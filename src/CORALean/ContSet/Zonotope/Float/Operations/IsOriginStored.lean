module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# Whether a zonotope stores the origin alone

Center, generators and error box are `0`, compared entry by entry: CORA.cpp then adds no input
solution.

## Inputs
* `Z` – zonotope

## Output
* whether every stored number is `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every stored number is `0`. -/
def Zonotope.isOriginStored (Z : Zonotope (Vec 𝕋 n)) : Bool :=
  ((List.finRange n).all fun i => le (Z.c i) zero && le zero (Z.c i) &&
      le zero (Z.I_error.inf i) && le (Z.I_error.sup i) zero) &&
    (List.finRange Z.h).all fun j => (List.finRange n).all fun i =>
      le (Z.G j i) zero && le zero (Z.G j i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

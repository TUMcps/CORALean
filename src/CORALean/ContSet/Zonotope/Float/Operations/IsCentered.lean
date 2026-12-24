module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# Whether `0` is seen to lie in a zonotope

The center is `0` and the error box holds `0`, compared entry by entry: a sufficient test that `0 ∈
Z`.

## Inputs
* `Z` – zonotope

## Output
* whether the test succeeds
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

/-- The center is `0` and the error box holds `0`. -/
def Zonotope.isCentered (Z : Zonotope (Vec 𝕋 n)) : Bool :=
  (List.finRange n).all fun i => le (Z.c i) zero && le zero (Z.c i) && le (Z.I_error.inf i) zero
    && le zero (Z.I_error.sup i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

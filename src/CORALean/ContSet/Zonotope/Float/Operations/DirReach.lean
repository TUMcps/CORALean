module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# How far the generators reach along a direction

The sum of `|a·g_j|` over the generators, rounded up, the support function of the centered
zonotope.

## Inputs
* `Z` – zonotope
* `a` – direction

## Output
* upper bound of the reach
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

/-- `Σ_j |a·g_j|`, rounded up. -/
def Zonotope.dirReach (Z : Zonotope (Vec 𝕋 (n + 1))) (a : Vec 𝕋 (n + 1)) : 𝕋 :=
  sumUp fun j => maximum (dotUp a (Z.G j)) (neg (dotDown a (Z.G j)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

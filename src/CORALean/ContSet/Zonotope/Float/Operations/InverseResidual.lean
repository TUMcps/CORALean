module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `Zonotope.inverseResidual`: how far a matrix is from an inverse, row by row

An upper bound of the absolute row sums of `1 - H P`: every entry between its two roundings, the
sums rounded up. A candidate `H` serves as an inverse of `P` where they are at most one half
(`Real.Zonotope.basis_reach`).

## Inputs
* `H` – candidate inverse
* `P` – square matrix
* `i` – row

## Output
* bound of the row
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.inverseResidual (H P : Mat 𝕋 n n) (i : Fin n) : 𝕋 :=
  sumUp fun j => maximum
    (absolute (subDown (if i = j then one else zero) (dotUp (H i) fun l => P l j)))
    (absolute (subUp (if i = j then one else zero) (dotDown (H i) fun l => P l j)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

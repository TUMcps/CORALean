module

public import CORALean.ContSet.Zonotope.Float.Operations.DirReach

@[expose] public section

/-!
# The bound of the zonotope norm by one direction

`G γ = p` and `|γ_j| ≤ t` give `|a·p| ≤ t Σ_j |a·g_j|` for every `a`, so the quotient, rounded
down, is below `‖p‖_Z`. `Zonotope.zonotopeNorm` takes the best of the facet normals; a caller that
knows the optimal direction, from the dual of its linear program, needs only this one.

## Inputs
* `Z` – zonotope
* `p` – point
* `a` – direction

## Output
* lower bound of the norm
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

/-- The lower bound `|a·p| / Σ_j |a·g_j|` the direction `a` gives, `0` where the sum is not
certified positive. -/
def Zonotope.zonotopeNormAt (Z : Zonotope (Vec 𝕋 (n + 1))) (p a : Vec 𝕋 (n + 1)) : 𝕋 :=
  if ltStrict zero (Z.dirReach a) = true then
    maximum (divDown (dotDown a p) (Z.dirReach a))
      (divDown (neg (dotUp a p)) (Z.dirReach a))
  else zero

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

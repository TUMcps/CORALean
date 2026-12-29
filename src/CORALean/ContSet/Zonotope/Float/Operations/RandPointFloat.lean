module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A random point of a zonotope from its factors

`c + G b`, the point of CORA.cpp's `Zonotope::rand_point` of the types `standard` and `extreme`
at the factors `b` that it drew. A matrix zonotope is its stacked zonotope.

## Inputs
* `c` – center
* `G` – generators, one per column
* `b` – factors

## Output
* the drawn point of the zonotope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `c + G b`, each entry the dot product of its row and the factors added to the center. -/
def Zonotope.randPointFloat (c : Vec 𝕋 n) (G : Mat 𝕋 n m) (b : Vec 𝕋 m) : Vec 𝕋 n :=
  fun i => addUp (c i) (dotUp (G i) b)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

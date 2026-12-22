module

public import CORALean.Global.Float.HalfRounded
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The stored midpoint of two centers

Split out of `LinComb.lean` (issue #62): used again by `ConZonotope.linComb`
and by `MidpointMemResidual.lean`, both outside this file.

Rounds the lower of the two directed midpoints; `midpointResidual` is what that
leaves to pay.

## Inputs
* `a` – first center
* `b` – second center

## Output
* stored midpoint of the two centers
-/

-- Authors:       Claude Opus 5
-- Written:       06-September-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The stored midpoint of the two centers. -/
def Zonotope.midpoint (a b : Vec 𝕋 n) : Vec 𝕋 n := fun i => halfDown (addDown (a i) (b i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.HalfRounded
public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# `Interval.center` over floats

CORA's `center`, the midpoint of the two bounds. `halfUp` is exact where the half is normal, so the
one rounding is then the sum, and `center` rounds it up: the stored center is at least the real
midpoint (`Theorems/CenterGe`).

## Inputs
* `I` – interval box

## Output
* vector of rounded midpoints of the coordinates
-/

-- Authors:       Claude Opus 5.5
-- Written:       02-October-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Any point of the box would do for a zonotope's center; the midpoint keeps the generators small.
The sum rounds up, so this is at least the real midpoint. -/
def Interval.center (I : Interval (Vec 𝕋 n)) : Vec 𝕋 n :=
  fun i => halfUp (addUp (I.inf i) (I.sup i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

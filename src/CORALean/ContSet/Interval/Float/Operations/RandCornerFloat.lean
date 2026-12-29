module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# An extreme point of an interval matrix from a random point

Every entry at the bound of its half: `hi` where the point lies above the middle, else `lo`.
CORA.cpp draws the extreme points of an interval matrix so, entry by entry of the stacked interval.

## Inputs
* `lo` – lower bound
* `hi` – upper bound
* `x` – point

## Output
* the corner of the interval
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Entry `i` is `hi` where `x` lies strictly above `(lo + hi) / 2`, else `lo`. -/
def Interval.randCornerFloat (lo hi x : Vec 𝕋 n) : Vec 𝕋 n :=
  fun i => if le (x i) (half (addUp (lo i) (hi i))) then lo i else hi i

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

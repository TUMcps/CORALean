module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A random point of an interval from its fractions

`lo + (hi - lo) u`, the point of CORA.cpp's `Interval::rand_point` at the fractions `u` that it
drew. For an extreme point (`snap`) a fraction of `1` or `0` takes the bound itself, so that an
infinite bound stays.

## Inputs
* `snap` – whether the fractions `0` and `1` take the bounds
* `lo` – lower bound
* `hi` – upper bound
* `u` – fractions

## Output
* the drawn point of the interval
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

/-- Entry `i` is `lo + (hi - lo) u`; with `snap`, `hi` at `u = 1` and `lo` at `u = 0`. -/
def Interval.randPointFloat (snap : Bool) (lo hi u : Vec 𝕋 n) : Vec 𝕋 n :=
  fun i =>
    if snap && le one (u i) && le (u i) one then hi i
    else if snap && le zero (u i) && le (u i) zero then lo i
    else addUp (lo i) (mulUp (addUp (hi i) (neg (lo i))) (u i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

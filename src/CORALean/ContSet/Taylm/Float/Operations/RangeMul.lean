module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# The product of two ranges

CORA.cpp's `Range * Range`: the smallest and the largest of the four corner products.

## Inputs
* `a` – an interval
* `b` – another one

## Output
* the range of the products
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The product of two ranges, CORA.cpp's `Range * Range`: the smallest and the largest of the four
corner products, the first two compared, then the last two, then the two results. A number is a
range with equal ends, for which CORA.cpp's `Range * s` gives the same numbers. -/
def Taylm.rangeMul (a b : Interval 𝕋) : Interval 𝕋 :=
  ⟨minimum (minimum (mulDown a.inf b.inf) (mulDown a.inf b.sup))
      (minimum (mulDown a.sup b.inf) (mulDown a.sup b.sup)),
    maximum (maximum (mulUp a.inf b.inf) (mulUp a.inf b.sup))
      (maximum (mulUp a.sup b.inf) (mulUp a.sup b.sup))⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

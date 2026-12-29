module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A point turned about the origin

CORA.cpp's `rot2d` of one point: the rotation matrix of `θ` times the point.

## Inputs
* `cos` – cosine
* `sin` – sine
* `θ` – angle
* `x` – first coordinate
* `y` – second coordinate

## Output
* the turned point
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `(cos θ x - sin θ y, sin θ x + cos θ y)`. -/
def Road.rot2dFloat (cos sin : 𝕋 → 𝕋) (θ x y : 𝕋) : 𝕋 × 𝕋 :=
  -- the entries of the rotation matrix
  let c := cos θ
  let s := sin θ
  -- the matrix times the point
  (addUp (mulUp c x) (mulUp (neg s) y),
    addUp (mulUp s x) (mulUp c y))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

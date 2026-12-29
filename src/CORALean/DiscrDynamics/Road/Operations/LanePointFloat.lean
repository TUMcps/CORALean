module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A point beside a path

`p + o (cos across s, sin across s)`, the form in which CORA.cpp's road functions move a point of
the path `p` by `o` deviation segments of width `s` in the direction `across`.

## Inputs
* `cos` – cosine
* `sin` – sine
* `across` – direction
* `o` – offset in segments
* `s` – width of a segment
* `x` – first coordinate
* `y` – second coordinate

## Output
* the moved point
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

/-- The point moved by `o s` in the direction `across`. -/
def Road.lanePointFloat (cos sin : 𝕋 → 𝕋) (across o s x y : 𝕋) : 𝕋 × 𝕋 :=
  (addUp x (mulUp o (mulUp (cos across) s)), addUp y (mulUp o (mulUp (sin across) s)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

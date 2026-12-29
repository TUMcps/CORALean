module

public import CORALean.ContSet.Polygon.Float.Operations.ContainsPoint

@[expose] public section

/-!
# Points of a polygon, each proved in it

CORA.cpp's random points of a polygon while its programs are checked: only given if a triangle of
the vertices of a piece holds every one of them (`Polygon.containsPoint`).

## Inputs
* `P` – the polygon
* `X` – the points

## Output
* the points, none if one of them is not proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def Polygon.pointsCertified (P : Polygon 𝕋) (X : Array (Vec 𝕋 2)) : Option (Array (Vec 𝕋 2)) :=
  if X.all (Polygon.containsPoint P) then some X else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval

@[expose] public section

/-!
# `Zonotope.isIntersectingBox`, whether the box of a zonotope meets a box

CORA's `isIntersecting_(Z, S, 'approx', tol)` for a box `S`, or for a zonotope `S` with its box: the
box of `Z` and `S` overlap in every coordinate, `S` widened by `tol`. A `false` proves the sets
apart, a `true` nothing.

## Inputs
* `Z` – the zonotope
* `S` – the box
* `tol` – how far `S` is widened in every coordinate

## Output
* false when a coordinate proves that no point of `Z` is within `tol` of a point of `S`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.isIntersectingBox (Z : Zonotope (Vec 𝕋 n)) (S : Interval (Vec 𝕋 n)) (tol : 𝕋) :
    Bool :=
  let B := Zonotope.interval Z
  -- no coordinate where the boxes are apart by more than `tol`
  !(List.finRange n).any fun i =>
    ltStrict (addUp (S.sup i) tol) (B.inf i) || ltStrict (B.sup i) (subDown (S.inf i) tol)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

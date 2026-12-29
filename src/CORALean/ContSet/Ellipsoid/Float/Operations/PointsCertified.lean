module

public import CORALean.ContSet.Ellipsoid.Float.Ellipsoid
public import CORALean.Global.Float.Interfaces
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Points of an ellipsoid, each proved by a solution of its shape equation

CORA.cpp's random points of an ellipsoid while its programs are checked. A point `p` is near the
ellipsoid of `Q` and `q` if some `w` with `wᵀ Q w ≤ 1` has `q + Q w` within `tol` of it, in each
coordinate, or within that share of the coordinate if it is larger than one. The `w` are the
client's; the check is over the rationals.

## Inputs
* `E` – the ellipsoid
* `tol` – the tolerance
* `P` – the points
* `W` – for each point the solution `w`

## Output
* the points, none if one of them is not proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.pointsCertified (E : Ellipsoid 𝕋 n) (tol : 𝕋) (P W : Array (Vec 𝕋 n)) :
    Option (Array (Vec 𝕋 n)) :=
  let near := fun (p w : Vec 𝕋 n) =>
    -- `Q w`, exactly
    let y : Fin n → ℚ := fun i => ∑ j, ToRat.toRat (E.Q i j) * ToRat.toRat (w j)
    (∑ i, ToRat.toRat (w i) * y i ≤ 1 : Bool) && (List.finRange n).all fun i =>
      (|ToRat.toRat (E.q i) + y i - ToRat.toRat (p i)| ≤
        ToRat.toRat tol * max 1 |ToRat.toRat (p i)| : Bool)
  if (List.range P.size).all fun k => near (P.getD k fun _ => zero) (W.getD k fun _ => zero)
  then some P else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

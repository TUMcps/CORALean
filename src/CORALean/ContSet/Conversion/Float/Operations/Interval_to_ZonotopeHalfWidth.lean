module

public import CORALean.ContSet.Zonotope.Float.Zonotope
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Center

@[expose] public section

/-!
# A box as a zonotope of its midpoint and half-width, over a floating-point scalar

CORA.cpp's box zonotope (`Zonotope::split`'s `aux_box`): the center `(inf + sup) / 2`
(`Interval.center`, rounded up) and one generator per coordinate along the diagonal, the
half-width `(sup - inf) / 2` (`Interval.radius`, rounded up), a flat coordinate included. The
center's gap to the rounding down goes into the lower end of the error box, so the zonotope holds
the box (`Interval.zonotopeHalfWidth_contains`). `Interval.zonotope` reaches both ends from the
stored center instead; at round-to-nearest the two radii differ when the center rounds.

## Inputs
* `I` – interval

## Output
* zonotope with the midpoint and the half-widths
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The zonotope of a box: its midpoint and its half-widths along the diagonal. -/
def Interval.zonotopeHalfWidth (I : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) where
  h := n
  c := I.center
  G := diagonalBlock I.radius
  I_error := ⟨fun i => subDown (half (addDown (I.inf i) (I.sup i))) (I.center i),
    fun _ => zero⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

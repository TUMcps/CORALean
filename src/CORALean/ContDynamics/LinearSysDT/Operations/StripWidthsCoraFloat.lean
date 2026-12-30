module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic

@[expose] public section

/-!
# CORA.cpp's half-widths of the strips, in floats

The half-width of the strip of an output of the set-based observers: the radius of the box of `V`,
each generator's absolute value summed from the last, plus the box of its rounding
(`stripWidthsCoraFloat_le`).

## Inputs
* `V` – noise zonotope

## Output
* the half-width of the strip of every output
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {p : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The half-widths of the strips. -/
def LinearSysDT.stripWidthsCoraFloat (V : Zonotope (Vec 𝕋 p)) : Vec 𝕋 p :=
  fun i => addUp (sumUp fun j => absolute (V.G j i)) (V.I_error.normMag i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

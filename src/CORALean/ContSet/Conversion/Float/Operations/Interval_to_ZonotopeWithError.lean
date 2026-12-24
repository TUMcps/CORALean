module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.OfError

@[expose] public section

/-!
# A box as a zonotope with an error box of its own

The zonotope of the box `B` and the error box `E`: CORA.cpp's box of the stored parts, with the
rounding kept apart.

## Inputs
* `B` – box
* `E` – error box

## Output
* zonotope of the box, with the error box
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The zonotope of `B`, its error box widened by `E`. -/
def Interval.zonotopeWithError (B E : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Plus.plus B.materialise.zonotope (Zonotope.ofError E)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Layers.Operations.FloorEnclosure
public import CORALean.NN.Layers.Operations.RelaxationOfMonotone

@[expose] public section

/-!
# The floor relaxation

`Relaxation.ofMonotone` at `floorEnclosure`: slope zero, the offset the middle of the floors of the
ends and the error half their distance. CORA.cpp's line of a floor layer (ml4acopf, no CORA layer):
slope 0, offset `(floor l + floor u) / 2`, radius `(floor u - floor l) / 2`; below `2⁵²` the values
are halves, so every operation is exact and the two agree bit for bit.

## Inputs
* none

## Output
* slope-zero relaxation of the floor
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The slope-zero relaxation of the floor. -/
def floorRelaxation : Relaxation 𝕋 := Relaxation.ofMonotone floorEnclosure

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

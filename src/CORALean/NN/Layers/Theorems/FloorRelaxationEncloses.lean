module

public import CORALean.NN.Layers.Operations.FloorRelaxation
public import CORALean.NN.Layers.Theorems.FloorEnclosureEncloses
public import CORALean.NN.Layers.Theorems.OfMonotoneEncloses

@[expose] public section

/-!
# The floor relaxation is sound

The floor is monotone and `floorEnclosure` brackets it, so `Relaxation.ofMonotone_encloses`
applies: on every box the floor lies within the error of the offset.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the relaxation is sound for the floor
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem floorRelaxation_encloses :
    (floorRelaxation (𝕋 := 𝕋)).Encloses fun t => (⌊t⌋ : ℝ) := by
  exact Relaxation.ofMonotone_encloses (fun _ _ h => by exact_mod_cast Int.floor_le_floor h)
    floorEnclosure_encloses

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

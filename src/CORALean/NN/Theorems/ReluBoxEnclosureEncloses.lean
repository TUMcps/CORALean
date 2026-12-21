module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# `reluBoxEnclosure` encloses `relu`

The ReLU is monotone, so its image of the endpoints encloses its image of the box.

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the box function encloses `relu`
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem reluBoxEnclosure_encloses :
    EnclosesScalar (reluBoxEnclosure (𝕋 := 𝕋)) Real.relu := by
  intro I x hl hu
  simp only [reluBoxEnclosure, toReal_maximum, toReal_zero, Real.relu]
  exact ⟨max_le_max hl le_rfl, max_le_max hu le_rfl⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

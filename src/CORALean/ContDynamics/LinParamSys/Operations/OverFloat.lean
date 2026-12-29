module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeries
public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut

@[expose] public section

/-!
# The states over a step at a constant matrix without an input

CORA's hull of the start set and its image, with the correction of `priv_tie`.

## Inputs
* `S` – series of the step
* `Z` – start set
* `Zend` – set at the end of the step

## Output
* the states over the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states over the step from `Z` without an input: the segments to the end `Zend` and the
correction. -/
def LinParamSys.StepSeries.overFloat (S : LinParamSys.StepSeries 𝕋 n)
    (Z Zend : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Plus.plus (Z.encloseCut Zend) (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋])
    (LinParamSys.tieFloat S.zonoPowers S.intPowers S.rem) Z)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinParamSys.Operations.MatZonoTimesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.StepSeriesFloat
public import CORALean.ContSet.Interval.Float.Operations.CenterMat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.MatPlus

@[expose] public section

/-!
# The end of a step at a constant matrix without an input

The image of the start set under the two parts of the exponential of `LinParamSys.stepSeriesFloat`.
`rest` acts apart from its center, which joins the matrix zonotope.

## Inputs
* `S` – series of the step
* `Z` – start set

## Output
* the states at the end of the step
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

/-- The end of the step from `Z` without an input: `(zono + mid) Z ⊕ (rest - mid) Z`. -/
def LinParamSys.StepSeries.endFloat (S : LinParamSys.StepSeries 𝕋 n) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 n) :=
  let mid := (Interval.point S.rest.centerMat).materialiseMat.inf
  let low := (Zonotope.matPlus S.zono (Zonotope.pointMat mid)).materialiseMat
  let high := (Interval.matPlus S.rest (Interval.point (-mid))).materialiseMat
  Plus.plus (LinParamSys.matZonoTimesFloat low Z).materialise
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) high Z)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

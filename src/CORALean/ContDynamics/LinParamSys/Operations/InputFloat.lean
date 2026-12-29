module

public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeries
public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat

@[expose] public section

/-!
# What an input adds within a step at a constant matrix

`LinParamSys.inputSeriesFloat` of the input matrix `1`, at the series of the step.

## Inputs
* `S` – series of the step
* `normA` – norm bound of the matrices
* `r` – step
* `V` – input set, with the origin

## Output
* the part of the input, or none without a bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- What an input in `V` adds: `inputSeriesFloat` of the input matrix `1`, without a constant input
and without a reduction. -/
def LinParamSys.StepSeries.inputFloat (S : LinParamSys.StepSeries 𝕋 n) (normA r : 𝕋)
    (V : Zonotope (Vec 𝕋 n)) : Option (Zonotope (Vec 𝕋 n)) :=
  (LinParamSys.inputSeriesFloat (some fun i j => if i = j then one else zero) (fun _ => zero) V
    (fun _ => zero) S.zonoPowers S.intPowers S.rem r normA (2 ^ 62)).map (·.input.materialise)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

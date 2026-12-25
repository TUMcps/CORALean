module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerZonotopesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat

@[expose] public section

/-!
# The input solution of a constant matrix with one parameter

`priv_mapping_matrix` for constant parameters and one generator, and what follows from it: the
powers of `r A` as polynomials in the parameter, the remainder of the exponential over the step, a
norm bound of `A`, then `inputSeriesFloat` and `tieFloat`.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – centered input set
* `uTrans` – constant input
* `A` – matrix zonotope with one generator
* `r` – step
* `η` – Taylor order
* `order` – zonotope order

## Output
* the input solution and the correction mapping `F`, `none` where a bound is missing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series of a one-generator matrix at constant parameters, then the input solution and `F`. -/
def LinParamSys.inputSeriesOneParamFloat (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n)
    (U : Zonotope (Vec 𝕋 m)) (uTrans : Vec 𝕋 m) (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (η order : ℕ) :
    Option (LinParamSys.InputSeries 𝕋 n × Interval (Mat 𝕋 n n)) :=
  if A.h = 1 then do
    let rem ← MatExp.exponentialRemainder (Interval.smul r r A.matInterval).materialiseMat η
    let P := MatExp.oneParamPowerZonotopes A r η                            -- powers of `r A`
    let res ← LinParamSys.inputSeriesFloat B c U uTrans P [] rem r
      (MatExp.normUpperBound A.matInterval) order
    pure (res, LinParamSys.tieFloat P [] rem)
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

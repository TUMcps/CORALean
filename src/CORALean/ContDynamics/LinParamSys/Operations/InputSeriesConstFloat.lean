module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.StepSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat

@[expose] public section

/-!
# `LinParamSys.inputSeriesConstFloat`, the input solution for constant parameters

The series of `stepSeriesFloat`, whose second power keeps the products of two parameters, then
`inputSeriesFloat` and `tieFloat`.

## Inputs
* `B` – input matrix, if any
* `c` – constant offset
* `U` – centered input set
* `uTrans` – constant input
* `A` – matrix zonotope of the system
* `r` – step
* `k` – intermediate order, the number of matrix-zonotope powers
* `η` – Taylor order
* `order` – zonotope order

## Output
* the input solution and the mapping of the start state, or none without a series or a bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series at a constant matrix, then the input solution and `F`. -/
def LinParamSys.inputSeriesConstFloat (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n)
    (U : Zonotope (Vec 𝕋 m)) (uTrans : Vec 𝕋 m) (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋)
    (k η order : ℕ) : Option (LinParamSys.InputSeries 𝕋 n × Interval (Mat 𝕋 n n)) := do
  let S ← LinParamSys.stepSeriesFloat A r k η
  let res ← LinParamSys.inputSeriesFloat B c U uTrans S.zonoPowers S.intPowers S.rem r
    (MatExp.normUpperBound A.matInterval) order
  pure (res, LinParamSys.tieFloat S.zonoPowers S.intPowers S.rem)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSeriesFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TieFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MatMul
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `LinParamSys.inputSeriesVaryingFloat`, the input solution for time-varying parameters

CORA's `expmIndMixed` rounded outward, then `inputSeriesFloat` and `tieFloat`. The powers of `r A`
are products of independent members: matrix zonotopes up to the intermediate order, by the set
product with `r A`, and from there interval matrices up to the Taylor order.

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
* the input solution and the mapping of the start state, or none without a bound, or where `k` is
  not between `1` and `η`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The powers `r A`, `(r A)²`, …, `(r A)ᵏ`, each the one before times `r A`. -/
@[step_of LinParamSys.inputSeriesVaryingFloat]
def LinParamSys.step_varyingZonoPowers (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (k : ℕ) :
    List (Zonotope (Mat 𝕋 n n)) :=
  let rA := (Zonotope.matSmul r r A).materialiseMat
  List.iterate (fun P => (Zonotope.matMul P rA).materialiseMat) rA k

/-- The powers `k + 1` to `η` as interval matrices, the first the box of `r A` times that of the
last zonotope power. -/
@[step_of LinParamSys.inputSeriesVaryingFloat]
def LinParamSys.step_varyingIntPowers (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (k η : ℕ) :
    List (Interval (Mat 𝕋 n n)) :=
  let rA := (Zonotope.matSmul r r A).materialiseMat
  let box := rA.matInterval.materialiseMat
  let last := (fun P => (Zonotope.matMul P rA).materialiseMat)^[k - 1] rA
  List.iterate (fun I => (Interval.matMul I box).materialiseMat)
    (Interval.matMul box last.matInterval.materialiseMat).materialiseMat (η - k)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The mixed series of independent powers, then the input solution and `F`. -/
def LinParamSys.inputSeriesVaryingFloat (B : Option (Mat 𝕋 n m)) (c : Vec 𝕋 n)
    (U : Zonotope (Vec 𝕋 m)) (uTrans : Vec 𝕋 m) (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋)
    (k η order : ℕ) : Option (LinParamSys.InputSeries 𝕋 n × Interval (Mat 𝕋 n n)) :=
  if 1 ≤ k ∧ k ≤ η then do
    let rem ← MatExp.exponentialRemainder (Interval.smul r r A.matInterval).materialiseMat η
    -- the powers of `r A`, zonotopes and then intervals
    let P := LinParamSys.step_varyingZonoPowers A r k
    let Q := LinParamSys.step_varyingIntPowers A r k η
    let res ← LinParamSys.inputSeriesFloat B c U uTrans P Q rem r
      (MatExp.normUpperBound A.matInterval) order
    pure (res, LinParamSys.tieFloat P Q rem)
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

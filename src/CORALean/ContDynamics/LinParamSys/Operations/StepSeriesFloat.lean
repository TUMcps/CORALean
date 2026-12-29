module

public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContDynamics.LinParamSys.Definitions.StepSeries
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsZonoFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmOneParamFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.OneParamPowerZonotopesFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MatMul
public import CORALean.ContSet.Zonotope.Float.Operations.MatPlus
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The series of a step at constant parameters

CORA's `priv_mappingMatrix` for parameters that are constant over the step, rounded outward. With
one generator the whole series is a polynomial in the parameter (`MatExp.expmOneParam`). With
several it is CORA's `expmMixed`: the orders up to two in the parameters at once
(`MatExp.dependentTermsZonoFloat`), the orders `3, …, k` as matrix zonotopes, each the one before
times `r A`, and from there interval matrices up to the Taylor order.

## Inputs
* `A` – matrix zonotope of the system
* `r` – step
* `k` – intermediate order, at least two for several generators
* `η` – Taylor order

## Output
* the series, or none without a remainder or for an order out of range
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The series of one parameter: the box of `expmOneParam` holds the remainder. -/
@[step_of LinParamSys.stepSeriesFloat]
def LinParamSys.step_seriesOne (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (η : ℕ) :
    Option (LinParamSys.StepSeries 𝕋 n) := do
  let E ← MatExp.expmOneParam A r η
  let rem ← MatExp.exponentialRemainder (Interval.smul r r A.matInterval).materialiseMat η
  pure ⟨{ E with I_error := Interval.point fun _ _ => zero }, E.I_error,
    MatExp.oneParamPowerZonotopes A r η, [], rem⟩

/-- The powers `P, P (r A), …`, `j` of them. -/
@[step_of LinParamSys.stepSeriesFloat]
def LinParamSys.step_seriesPowers (rA : Zonotope (Mat 𝕋 n n)) :
    ℕ → Zonotope (Mat 𝕋 n n) → List (Zonotope (Mat 𝕋 n n))
  | 0, _ => []
  | j + 1, P => P :: LinParamSys.step_seriesPowers rA j (Zonotope.matMul P rA).materialiseMat

/-- The sum with the terms `P / i!` of the orders from `i` on. -/
@[step_of LinParamSys.stepSeriesFloat]
def LinParamSys.step_seriesSum :
    ℕ → Zonotope (Mat 𝕋 n n) → List (Zonotope (Mat 𝕋 n n)) → Zonotope (Mat 𝕋 n n)
  | _, S, [] => S
  | i, S, P :: Ps =>
    let w := MatExp.invFactorialBounds (𝕋 := 𝕋) i
    LinParamSys.step_seriesSum (i + 1)
      (Zonotope.matPlus S (Zonotope.matSmul w.inf w.sup P)).materialiseMat Ps

/-- The series of several parameters, for `2 ≤ k < η`. -/
@[step_of LinParamSys.stepSeriesFloat]
def LinParamSys.step_seriesMixed (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (k η : ℕ) :
    Option (LinParamSys.StepSeries 𝕋 n) := do
  let rA := (Zonotope.matSmul r r A).materialiseMat
  -- 1. the square and the sum up to the second order, from `(r A) (1/r)` and `r`
  let (square, sum) := MatExp.dependentTermsZonoFloat
    (Zonotope.matSmul (divDown one r) (divUp one r) rA).materialiseMat r
  -- 2. the powers of the orders `3, …, k` and their terms
  let last := (fun P => (Zonotope.matMul P rA).materialiseMat)^[k - 2] square
  let higher := LinParamSys.step_seriesPowers rA (k - 2) (Zonotope.matMul square rA).materialiseMat
  -- 3. the interval powers from the order `k + 1` on, and their sum with the remainder
  let box := rA.matInterval.materialiseMat
  let next := (Interval.matMul box last.matInterval.materialiseMat).materialiseMat
  let rem ← MatExp.exponentialRemainder box η
  let rest ← MatExp.expIntervalMixedRest box next k η
  pure ⟨LinParamSys.step_seriesSum 3 sum higher, rest.materialiseMat, rA :: square :: higher,
    List.iterate (fun I => (Interval.matMul I box).materialiseMat) next (η - k), rem⟩


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series of `r A` at constant parameters. -/
def LinParamSys.stepSeriesFloat (A : Zonotope (Mat 𝕋 n n)) (r : 𝕋) (k η : ℕ) :
    Option (LinParamSys.StepSeries 𝕋 n) :=
  if ltStrict zero r = false ∨ η < 2 then none
  else if A.h = 1 then LinParamSys.step_seriesOne A r η
  else if 2 ≤ k ∧ k < η then LinParamSys.step_seriesMixed A r k η
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

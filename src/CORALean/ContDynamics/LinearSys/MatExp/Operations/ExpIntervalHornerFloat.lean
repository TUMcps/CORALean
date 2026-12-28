module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalInvNatFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpSeriesRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContSet.Interval.Float.Instances
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Operations.Smul
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The Horner scheme of an interval matrix exponential as CORA.cpp computes it

`aux_horner` of `expm_taylor_horner_scaling.cpp`, CORA's `priv_hornerTaylorSeries`: `I + A / N`,
then `I + A H / (N - i)`, and the remainder of the norm bound. The series is [1, Sec. 3.1].

## Inputs
* `A` – interval matrix
* `N` – order of the series

## Output
* enclosure of the exponential, `none` for the order zero, a count not above zero or a bound that
  does not converge

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The `i + 1` innermost brackets of the Horner scheme. -/
@[step_of MatExp.expIntervalHorner]
def MatExp.step_horner (A : Interval (Mat 𝕋 n n)) (N : ℕ) : ℕ → Interval (Mat 𝕋 n n)
  | 0 => (Interval.matPlus (MatExp.invNatSmul N A)
      (Interval.point (diagonalBlock fun _ => one))).materialiseMat
  | i + 1 => (Interval.matPlus
      (MatExp.invNatSmul (N - (i + 1))
        (Interval.matMul A (MatExp.step_horner A N i)).materialiseMat)
      (Interval.point (diagonalBlock fun _ => one))).materialiseMat


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The Horner scheme of order `N` with its remainder. -/
def MatExp.expIntervalHorner (A : Interval (Mat 𝕋 n n)) (N : ℕ) :
    Option (Interval (Mat 𝕋 n n)) :=
  if N = 0 then none else
  if !(List.range N).all (fun k => ltStrict zero (nsmulDown (k + 1) (one : 𝕋))) then none else
  (MatExp.expSeriesRemainder (MatExp.normUpperBound A) N).map fun r =>
    Interval.matPlus (MatExp.step_horner A N (N - 1)) ⟨fun _ _ => neg r, fun _ _ => r⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

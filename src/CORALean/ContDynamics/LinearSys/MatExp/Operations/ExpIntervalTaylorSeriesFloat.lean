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
# The Taylor series of an interval matrix exponential as CORA.cpp computes it

`aux_taylor` of `expm_taylor_horner_scaling.cpp`, CORA's `priv_taylorSeries`: the term of each
order from the one before it, times `A`, over the order; then the remainder of the norm bound. The
  series is [1, Sec. 3.1].

## Inputs
* `A` – interval matrix
* `N` – order of the series

## Output
* enclosure of the exponential, `none` if a count is not above zero or the bound does not converge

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

/-- The sum of the terms below order `k` and the term of order `k`. -/
@[step_of MatExp.expIntervalTaylorSeries]
def MatExp.step_taylor (A : Interval (Mat 𝕋 n n)) :
    ℕ → Interval (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)
  | 0 => (Interval.point fun _ _ => zero, Interval.point (diagonalBlock fun _ => one))
  | k + 1 =>
    let s := MatExp.step_taylor A k
    let next := if k = 0 then A else (Interval.matMul s.2 A).materialiseMat
    ((Interval.matPlus s.1 s.2).materialiseMat, (MatExp.invNatSmul (k + 1) next).materialiseMat)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series up to order `N` with its remainder; `none` also for a count not above zero. -/
def MatExp.expIntervalTaylorSeries (A : Interval (Mat 𝕋 n n)) (N : ℕ) :
    Option (Interval (Mat 𝕋 n n)) :=
  if !(List.range N).all (fun k => ltStrict zero (nsmulDown (k + 1) (one : 𝕋))) then none else
  (MatExp.expSeriesRemainder (MatExp.normUpperBound A) N).map fun r =>
    let s := MatExp.step_taylor A N
    Interval.matPlus (Interval.matPlus s.1 s.2) ⟨fun _ _ => neg r, fun _ _ => r⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

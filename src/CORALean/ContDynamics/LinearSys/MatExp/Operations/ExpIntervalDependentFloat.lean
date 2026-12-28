module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSeriesFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat

@[expose] public section

/-!
# The exponential of an interval matrix with dependent second-order terms, as CORA.cpp computes it

`expm.cpp`, CORA's `expm` [1, Sec. 3.1] at the step one: the second order with its dependencies
(`dependentTerms`), the higher powers from the exact square on, then the remainder.

## Inputs
* `A` – interval matrix
* `η` – order of the series

## Output
* interval matrix enclosing the exponential, `none` if the remainder has no halvings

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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series with dependent terms and its remainder. -/
def MatExp.expIntervalDependent (A : Interval (Mat 𝕋 n n)) (η : ℕ) :
    Option (Interval (Mat 𝕋 n n)) :=
  let t := MatExp.dependentTerms A one
  (MatExp.exponentialRemainder A η).map
    (Interval.matPlus (MatExp.expIntervalSeries A t.intH t.intSq 2 (η - 2)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

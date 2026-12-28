module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.DependentTermsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSeriesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic

@[expose] public section

/-!
# CORA's `expmMixed` of an interval matrix, as CORA.cpp computes it

`expm_mixed.cpp` at the step one [1, Sec. 3.1]: the second order with its dependencies, the series
up to the order `k` from the exact square, and apart from it the terms past `k` with the remainder.

## Inputs
* `A` – interval matrix
* `k` – order of the split
* `η` – order of the series

## Output
* the two parts of the enclosure, `none` if the remainder has no halvings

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

/-- The series with dependent terms split at the order `k`. -/
def MatExp.expIntervalMixed (A : Interval (Mat 𝕋 n n)) (k η : ℕ) :
    Option (Interval (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)) :=
  let t := MatExp.dependentTerms A one
  let next := Interval.matMul A (MatExp.powerFromInterval A t.intSq (k - 2))
  (MatExp.expIntervalMixedRest A next k η).map
    (Prod.mk (MatExp.expIntervalSeries A t.intH t.intSq 2 (k - 2)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

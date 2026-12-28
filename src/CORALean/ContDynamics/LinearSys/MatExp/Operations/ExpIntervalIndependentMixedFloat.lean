module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSeriesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatPlus

@[expose] public section

/-!
# CORA's `expmIndMixed` of an interval matrix, as CORA.cpp computes it

`expm_independent_mixed.cpp` [1, Sec. 3.1]: the series up to the order `k` and, apart from it, the
terms past `k` with the remainder, from the power `A A^k`.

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

/-- The series split at the order `k`. -/
def MatExp.expIntervalIndependentMixed (A : Interval (Mat 𝕋 n n)) (k η : ℕ) :
    Option (Interval (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)) :=
  -- the identity and the first order
  let start := Interval.matPlus (Interval.point (diagonalBlock fun _ => one))
    (Interval.smul (MatExp.invFactorialBounds 1).inf (MatExp.invFactorialBounds 1).sup A)
  let next := Interval.matMul A (MatExp.powerFromInterval A A (k - 1))
  (MatExp.expIntervalMixedRest A next k η).map
    (Prod.mk (MatExp.expIntervalSeries A start A 1 (k - 1)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

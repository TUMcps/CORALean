module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSeriesFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat

@[expose] public section

/-!
# The second part of CORA.cpp's split exponential series

`priv_expm_continued`: from the power of order `k + 1`, the term of that order, the further terms
up to `η` and the remainder of the series. The series is [1, Sec. 3.1].

## Inputs
* `A` – interval matrix
* `P` – power of order `k + 1`
* `k` – order at which the series is split
* `η` – order of the series

## Output
* interval matrix of the terms past order `k`, `none` if the remainder has no halvings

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

/-- The terms past the split with the remainder. -/
def MatExp.expIntervalMixedRest (A P : Interval (Mat 𝕋 n n)) (k η : ℕ) :
    Option (Interval (Mat 𝕋 n n)) :=
  (MatExp.exponentialRemainder A η).map
    (Interval.matPlus (MatExp.expIntervalSeries A
      (Interval.smul (MatExp.invFactorialBounds (k + 1)).inf
        (MatExp.invFactorialBounds (k + 1)).sup P) P (k + 1) (η - (k + 1))))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

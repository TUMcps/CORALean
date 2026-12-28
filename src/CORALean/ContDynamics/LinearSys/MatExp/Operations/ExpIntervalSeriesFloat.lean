module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Operations.Smul

@[expose] public section

/-!
# Terms of the exponential series continued from a power, as CORA.cpp adds them

`priv_expm_series.cpp`: from a partial sum `S` and the power `P` of order `o`, the powers
`P A, P A A, ...` scaled by `1 / (o + j)!` are added one after the other. The series is [1, Sec.
3.1].

## Inputs
* `A` – interval matrix
* `S` – partial sum
* `P` – power of order `o`
* `o` – order of `P`

## Output
* the sum with the further terms, as many as the last argument
  says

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

/-- The partial sum with the terms of the orders `o + 1, ..., o + m`. -/
def MatExp.expIntervalSeries (A S P : Interval (Mat 𝕋 n n)) (o : ℕ) :
    ℕ → Interval (Mat 𝕋 n n)
  | 0 => S
  | m + 1 => Interval.matPlus (MatExp.expIntervalSeries A S P o m)
      (Interval.smul (MatExp.invFactorialBounds (o + (m + 1))).inf
        (MatExp.invFactorialBounds (o + (m + 1))).sup (MatExp.powerFromInterval A P (m + 1)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The series of the exponential over a step

What CORA's `priv_mappingMatrix` [1] returns for the matrix `r A` of a step: a set around `e^{r
A}` in two parts, `zono` for the low orders and `rest` for the others, the powers of `r A` as
matrix zonotopes and then as interval matrices, and the remainder past the last order.

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The two parts of the exponential of a step, the powers of `r A` and the remainder. -/
structure LinParamSys.StepSeries (𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  zono : Zonotope (Mat 𝕋 n n)
  rest : Interval (Mat 𝕋 n n)
  zonoPowers : List (Zonotope (Mat 𝕋 n n))
  intPowers : List (Interval (Mat 𝕋 n n))
  rem : Interval (Mat 𝕋 n n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

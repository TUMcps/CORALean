module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoPartialSumFloat
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.MatPlus
public import CORALean.ContSet.Zonotope.Float.Operations.OfIntervalMat
public import CORALean.ContSet.Zonotope.Float.Operations.Transpose

@[expose] public section

/-!
# The exponential of a matrix zonotope as CORA.cpp computes it

`zonotope/expm_independent.cpp`, CORA's `expmInd` (to which `expm` defers) [1, Sec. 3.1]: the
identity, then the powers `M^i` scaled by `1 / i!` added one after the other, then the remainder of
the series at the interval matrix of `M` as a matrix zonotope with one generator per entry, column
by column.

## Inputs
* `M` – matrix zonotope
* `η` – order of the series

## Output
* matrix zonotope enclosing the exponential, `none` if the remainder has no halvings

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

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series of the exponential with its remainder. -/
def MatExp.expMatZonoSum (M : Zonotope (Mat 𝕋 n n)) (η : ℕ) : Option (Zonotope (Mat 𝕋 n n)) :=
  (MatExp.exponentialRemainder M.matInterval η).map fun R =>
    -- one generator per entry of the remainder, column by column
    Zonotope.matPlus (MatExp.expMatZonoPartialSum M η)
      (Zonotope.ofIntervalMat R.transpose).transpose

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

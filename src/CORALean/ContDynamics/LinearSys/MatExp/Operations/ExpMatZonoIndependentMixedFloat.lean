module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpMatZonoPartialSumFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MatMul
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat

@[expose] public section

/-!
# CORA's `expmIndMixed` of a matrix zonotope, as CORA.cpp computes it

`zonotope/expm_independent_mixed.cpp` [1, Sec. 3.1]: the matrix zonotope series up to the order
`k`, and apart from it the terms past `k` of the interval matrix of the set with the remainder.

## Inputs
* `M` – matrix zonotope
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

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The series split at the order `k`, the tail as an interval matrix. -/
def MatExp.expMatZonoIndependentMixed (M : Zonotope (Mat 𝕋 n n)) (k η : ℕ) :
    Option (Zonotope (Mat 𝕋 n n) × Interval (Mat 𝕋 n n)) :=
  let box := M.matInterval
  -- the power past the split, of the boxes
  let next := (Interval.matMul box (M.mpower k).matInterval).materialiseMat
  (MatExp.expIntervalMixedRest box next k η).map
    (Prod.mk (MatExp.expMatZonoPartialSum M k))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

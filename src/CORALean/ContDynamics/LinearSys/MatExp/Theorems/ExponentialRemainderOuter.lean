module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExponentialRemainder
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSubExpTaylorMemExpRemainderInterval
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.MemExponentialRemainderOfAbsLe

@[expose] public section

/-!
# The Taylor remainder of the exponential of every member lies in `exponentialRemainder`

[1, Eq. 6] at one matrix gives `|e^M - Σ_{i ≤ η} Mⁱ/i!| ≤ e^{|M|} - Σ_{i ≤ η} |M|ⁱ/i!` entrywise.
That bound at a member `M` of the box is under the one at `abs(intMat)`
(`mem_exponentialRemainder_of_abs_le`).

## Inputs
* `A` – interval matrix
* `η` – Taylor order
* `M` – member matrix

## Hypotheses
* `hM` – member lies in the interval matrix

## Conclusion
* the member's Taylor remainder lies in the remainder enclosure

## References

* [1] [M. Althoff and B. H. Krogh. "Avoiding Geometric Intersection Operations in Reachability
      Analysis of Hybrid Systems". Proceedings of the International Conference on Hybrid Systems:
      Computation and Control,
      2012.](../../../../../../references/2012/althoff-hscc-avoiding-intersection.md)
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       14-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The Taylor remainder of `e^M` of every `M` in the box lies in `exponentialRemainder`. -/
theorem MatExp.exponentialRemainder_outer (A : Interval (Mat ℝ n n)) (η : ℕ) {M : Mat ℝ n n}
    (hM : M ∈ A.toSet) :
    exp M - MatExp.expTaylor M η ∈
      (MatExp.exponentialRemainder A η).toSet := by
  refine MatExp.mem_exponentialRemainder_of_abs_le A η hM fun j k => ?_
  have h := MatExp.exp_sub_expTaylor_mem_expRemainderInterval M zero_le_one η j k
  rwa [one_smul] at h

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

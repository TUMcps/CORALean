module

public import CORALean.ContSet.Zonotope.Real.Operations.MtimesMatZonotope
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# A matrix zonotope's product over-approximates every matrix it denotes

The result is [1, Eq. 10] with a vector zonotope as the second factor.

The factors `q` of the point and `p` of the matrix, and their products `p_l q_j`, are factors of the
three generator blocks. The products are in `[-1, 1]` and taken as free.

## Inputs
* `M` – matrix zonotope
* `Z` – zonotope

## Hypotheses
* none

## Conclusion
* all products lie in the result

## References

* [1] [M. Althoff, B. H. Krogh and O. Stursberg. "Analyzing Reachability of Linear Dynamic Systems
      with Parametric Uncertainties". Modeling, Design, and Simulation of Systems with
      Uncertainties,
      2011.](../../../../../../references/2011/althoff-reachability-parametric-uncertainties.md)
-/

-- Authors:       Claude Opus 5
-- Written:       06-September-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.mtimesMatZonotope_outer (M : Zonotope (Mat ℝ m n))
    (Z : Zonotope (Vec ℝ n)) : -- --- CONCL ---
    (⋃ A ∈ M.toSet, (A *ᵥ ·) '' Z.toSet)
      ⊆ (Zonotope.mtimesMatZonotope M Z).toSet := by -- --- PROOF ---
  rintro y hy
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
  obtain ⟨A, ⟨p, hp, rfl⟩, x, ⟨q, hq, rfl⟩, rfl⟩ := hy
  -- the factors of `Z`, those of `M`, and their products
  refine ⟨Fin.append (Fin.append q p)
      (fun k => p (finProdFinEquiv.symm k).1 * q (finProdFinEquiv.symm k).2), ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_)
    · simp only [Fin.append_left]
      exact Fin.addCases (fun i => by simpa using hq i) (fun j => by simpa using hp j) k
    · simp only [Fin.append_right, abs_mul]
      exact mul_le_one₀ (hp _) (abs_nonneg _) (hq _)
  · show _ = M.c *ᵥ Z.c + ∑ k : Fin (Z.h + M.h + M.h * Z.h), _ • _
    -- the sum over the three blocks, the cross block over the pairs
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Zonotope.mtimesMatZonotope, Fin.append_left, Fin.append_right]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun t : Fin M.h × Fin Z.h => (p t.1 * q t.2) • (M.G t.1 *ᵥ Z.G t.2)) fun _ => rfl,
      Fintype.sum_prod_type, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.sum_mulVec,
      Matrix.mulVec_sum]
    have hcross : ∀ l, (p l • M.G l) *ᵥ (Z.c + ∑ j, q j • Z.G j)
        = p l • (M.G l *ᵥ Z.c) + ∑ j, (p l * q j) • (M.G l *ᵥ Z.G j) := fun l => by
      rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.smul_mulVec]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul])
    simp only [hcross, Finset.sum_add_distrib, Matrix.mulVec_smul]
    abel

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

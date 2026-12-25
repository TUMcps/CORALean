module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpTaylor
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# A series under the exponential series of a matrix, and its tail

Vectors `f k` within `B^k c/k!` entry by entry are summable, and their sum past the order `η` is
within `(e^B - Σ_{i ≤ η} B^i/i!) c`.

## Inputs
* `B` – matrix
* `c` – vector
* `f` – terms
* `η` – order

## Hypotheses
* `hf` – entrywise bound

## Conclusion
* summability and the bound of the tail
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.abs_tsum_le_exp_sub_expTaylor (B : Mat ℝ n n) (c : Vec ℝ n) {f : ℕ → Vec ℝ n}
    (hf : ∀ k i, |f k i| ≤ (((Nat.factorial k : ℝ)⁻¹ • B ^ k) *ᵥ c) i) (η : ℕ) : -- --- CONCL ---
    Summable f ∧ ∀ i, |(∑' k, f (k + (η + 1))) i|
      ≤ ((exp B - MatExp.expTaylor B η) *ᵥ c) i := by -- --- PROOF ---
  -- the entry `i` of `M c`, linear in `M`
  have hsum : ∀ i, HasSum (fun k => (((Nat.factorial k : ℝ)⁻¹ • B ^ k) *ᵥ c) i)
      ((exp B *ᵥ c) i) := fun i => by
    let L : Mat ℝ n n →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp ((Matrix.mulVecBilin ℝ ℝ).flip c)
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).map L L.continuous_of_finiteDimensional
  have hfi : ∀ i, Summable fun k => f k i := fun i =>
    Summable.of_norm_bounded (hsum i).summable fun k => hf k i
  have hs : Summable f := Pi.summable.mpr hfi
  refine ⟨hs, fun i => ?_⟩
  have htail : Summable fun k => f (k + (η + 1)) :=
    (summable_nat_add_iff (η + 1)).mpr hs
  have hg := (summable_nat_add_iff (η + 1)).mpr (hsum i).summable
  rw [tsum_apply htail, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hg.hasSum fun k => hf _ i).trans (le_of_eq ?_)
  have h := (hsum i).summable.sum_add_tsum_nat_add (η + 1)
  rw [(hsum i).tsum_eq] at h
  rw [Matrix.sub_mulVec, Pi.sub_apply, ← h, MatExp.expTaylor, Matrix.sum_mulVec,
    Finset.sum_apply, add_sub_cancel_left]

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# The determinant of a rational matrix, computed

The expansion along the first row, minors of zero entries skipped. `Matrix.det` sums over all
permutations and is no program to run; this one is exact and meant for the small matrices of a facet
normal, as its cost grows with the factorial of the size.

## Inputs
* none

## Output
* the determinant of the rational matrix
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `∑ⱼ (-1)ʲ M₀ⱼ det(M without row 0 and column j)`. -/
def detLaplace : (n : ℕ) → (Fin n → Fin n → ℚ) → ℚ
  | 0, _ => 1
  | n + 1, M => ∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * M 0 j *
      (if M 0 j = 0 then 0 else detLaplace n fun a b => M a.succ (j.succAbove b))


/-- The expansion is the determinant. -/
theorem detLaplace_eq : ∀ (n : ℕ) (M : Fin n → Fin n → ℚ), detLaplace n M = (Matrix.of M).det
  | 0, M => by simp [detLaplace]
  | n + 1, M => by
    rw [detLaplace, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp [h]
    · rw [detLaplace_eq n]; rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Interval.Float.Operations.SumTermsMat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Real.Theorems.MemMat

@[expose] public section

/-!
# `Interval.sumTermsMat` holds every sum of members of its terms

By induction over the terms: the empty sum is the zero matrix, and each further term is one interval
sum (`Interval.matPlus_outer`).

## Inputs
* `f` – interval matrices of the terms
* `F` – members of the terms
* `N` – number of terms

## Hypotheses
* `h` – every member lies in its term

## Conclusion
* the sum of the members lies in the interval sum
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.sumTermsMat_outer {f : ℕ → Interval (Mat 𝕋 m n)} {F : ℕ → Mat ℝ m n} {N : ℕ}
    (h : ∀ k < N, F k ∈ (f k).toSet) : -- --- CONCL ---
    ∑ k ∈ Finset.range N, F k ∈ (Interval.sumTermsMat f N).toSet := by -- --- PROOF ---
  induction N with
  | zero =>
    refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
    show toReal FloatOps.zero ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ toReal FloatOps.zero
    simp [toReal_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Interval.sumTermsMat, Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ (ih fun k hk => h k (by omega)) (h N (by omega))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

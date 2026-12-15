module

public import CORALean.ContSet.Taylm.Float.Operations.DetMerged
public import CORALean.ContSet.Taylm.Float.Theorems.MinusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.PlusMergedOuter
public import CORALean.ContSet.Taylm.Float.Theorems.TimesMergedOuter
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# `Taylm.detMerged` encloses the determinant

## Inputs
* none

## Hypotheses
* none

## Conclusion
* the model encloses the determinant of the pointwise matrix of the functions
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The fold of `detMerged`: from a model of `F`, the terms added at an even index `j + 1` and
subtracted at an odd one enclose `F` plus the signed sum of the terms' functions. -/
private theorem aux_fold {d : ℕ} (term : Fin (d + 2) → Taylm 𝕋 n)
    (g : Fin (d + 2) → Vec ℝ n → ℝ) (hg : ∀ j, (term j).Encloses (g j)) : -- --- CONCL ---
    ∀ (L : List (Fin (d + 1))) (D : Taylm 𝕋 n) (F : Vec ℝ n → ℝ), D.Encloses F →
    (L.foldl (fun D j => if (j.val + 1) % 2 = 0 then D.plusMerged (term j.succ)
        else D.minusMerged (term j.succ)) D).Encloses
      fun t => F t + (L.map fun j => (-1) ^ (j.val + 1) * g j.succ t).sum := by -- --- PROOF ---
  intro L
  induction L with
  | nil => intro D F h; simpa using h
  | cons j L ih =>
    intro D F h
    have hstep : (if (j.val + 1) % 2 = 0 then D.plusMerged (term j.succ)
        else D.minusMerged (term j.succ)).Encloses
          fun t => F t + (-1) ^ (j.val + 1) * g j.succ t := by
      by_cases hj : (j.val + 1) % 2 = 0
      · rw [if_pos hj, (Nat.even_iff.mpr hj).neg_one_pow]
        simpa using Taylm.plusMerged_outer h (hg j.succ)
      · rw [if_neg hj, (Nat.odd_iff.mpr (by omega)).neg_one_pow]
        simpa [sub_eq_add_neg] using Taylm.minusMerged_outer h (hg j.succ)
    have := ih _ _ hstep
    simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using this


-- =======================================  MAIN THEOREM  ======================================= --

theorem Taylm.detMerged_outer : -- --- CONCL ---
    ∀ {d : ℕ} {A : Fin (d + 1) → Fin (d + 1) → Taylm 𝕋 n}
    {f : Fin (d + 1) → Fin (d + 1) → Vec ℝ n → ℝ}, (∀ i j, (A i j).Encloses (f i j)) →
    (Taylm.detMerged A).Encloses fun t => (Matrix.of fun i j => f i j t).det := by -- --- PROOF ---
  intro d
  induction d with
  | zero => intro A f h; simpa [Taylm.detMerged, Matrix.det_unique] using h 0 0
  | succ d ih =>
    intro A f h
    -- the terms `A₀ⱼ · det Mⱼ` enclose `f₀ⱼ · det` of the minors
    let g : Fin (d + 2) → Vec ℝ n → ℝ := fun j t =>
      f 0 j t * (Matrix.of fun i l => f i.succ (j.succAbove l) t).det
    have hg : ∀ j : Fin (d + 2), (Taylm.timesMerged (A 0 j).maxOrder (A 0 j)
        (Taylm.detMerged fun i l => A i.succ (j.succAbove l))).Encloses (g j) := fun j =>
      Taylm.timesMerged_outer _ (h 0 j)
        (ih (A := fun i l => A i.succ (j.succAbove l)) (f := fun i l => f i.succ (j.succAbove l))
          fun i l => h _ _)
    have hf := aux_fold _ g hg (List.finRange (d + 1)) _ _ (hg 0)
    -- the fold is the Laplace expansion along the first row
    refine fun t ht => ?_
    have := hf t ht
    simp only [Taylm.detMerged] at *
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, ← Fin.sum_univ_def] at *
    simpa [g, Matrix.submatrix, mul_assoc] using this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

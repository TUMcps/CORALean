module

public import CORALean.ContSet.Interval.Float.Operations.MatPlus
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Real.Theorems.MemMat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# A member of a matrix zonotope with one generator, by its one factor

The member is `C₀ + β G`: the center plus the member's part in the error box is `C₀`, which the
interval sum of the center and the box holds, and `G` is the stored generator.

## Inputs
* `M` – matrix zonotope
* `A` – member of the matrix zonotope

## Hypotheses
* `h` – one generator
* `hA` – `A` lies in the matrix zonotope

## Conclusion
* a center in the widened center and a factor in `[-1, 1]` give the member
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.exists_mem_oneParam (M : Zonotope (Mat 𝕋 n n)) (h : M.h = 1) {A : Mat ℝ n n}
    (hA : A ∈ M.toSet) : -- --- CONCL ---
    ∃ (C₀ : Mat ℝ n n) (β : ℝ),
      C₀ ∈ (Interval.matPlus (Interval.point M.c) M.I_error).toSet ∧
      toRealMat (M.G ⟨0, by omega⟩) ∈ (Interval.point (M.G ⟨0, by omega⟩)).toSet ∧
      |β| ≤ 1 ∧ C₀ + β • toRealMat (M.G ⟨0, by omega⟩) = A := by -- --- PROOF ---
  obtain ⟨a, ⟨β, hβ, ha⟩, e, he, rfl⟩ := hA
  set j : Fin M.h := ⟨0, by omega⟩ with hj
  -- the one generator's term is the whole sum
  have hsum : a = toRealMat M.c + β j • toRealMat (M.G j) := by
    rw [ha]
    congr 1
    exact Fintype.sum_eq_single j fun k hk =>
      absurd (Fin.ext (by have h : k.val < M.h := k.isLt; simp only [hj]; omega)) hk
  refine ⟨toRealMat M.c + e, β j, Interval.matPlus_outer _ _
    (Real.Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩) he,
    Real.Interval.mem_mat_iff.mpr fun _ _ => ⟨le_rfl, le_rfl⟩, hβ j, ?_⟩
  show _ = a + e
  rw [hsum]; abel

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

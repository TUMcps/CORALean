module

public import CORALean.ContDynamics.LinParamSys.Operations.ExtendMatFloat
public import CORALean.ContSet.Interval.Real.Theorems.MemMat
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The matrices `[M u; 0 0]` lie in `extendMatFloat`

## Inputs
* `Z` – set of the matrices `[M u]`
* `N` – matrix `[M u]`

## Hypotheses
* `hN` – matrix in the set

## Conclusion
* the matrix with a zero row below lies in the extended set
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinParamSys.mem_extendMatFloat {Z : Zonotope (Mat 𝕋 n (n + 1))} {N : Mat ℝ n (n + 1)}
    (hN : N ∈ Z.toSet) : -- --- CONCL ---
    (Fin.append N fun _ : Fin 1 => fun _ => 0 : Mat ℝ (n + 1) (n + 1))
      ∈ (LinParamSys.extendMatFloat Z).toSet := by -- --- PROOF ---
  obtain ⟨_, ⟨β, hβ, rfl⟩, e, he, rfl⟩ := hN
  -- the zero row of a float matrix is one of the real matrix
  have hrow : ∀ M : Mat 𝕋 n (n + 1), toRealMat (Fin.append M (fun _ : Fin 1 => fun _ => zero) :
      Mat 𝕋 (n + 1) (n + 1))
        = (Fin.append (toRealMat M) fun _ : Fin 1 => fun _ => 0 : Mat ℝ (n + 1) (n + 1)) := by
    intro M
    funext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · show toReal ((Fin.append M (fun _ : Fin 1 => fun _ => zero) : Fin (n + 1) → _) _ j) = _
      rw [Fin.append_left, Fin.append_left]; rfl
    · show toReal ((Fin.append M (fun _ : Fin 1 => fun _ => zero) : Fin (n + 1) → _) _ j) = _
      rw [Fin.append_right, Fin.append_right]; exact toReal_zero
  refine ⟨_, ⟨β, hβ, rfl⟩, (Fin.append e fun _ : Fin 1 => fun _ => 0 : Mat ℝ (n + 1) (n + 1)),
    ?_, ?_⟩
  · -- the box, a zero row in it
    refine Real.Interval.mem_mat_iff.mpr fun i j => ?_
    have h := Real.Interval.mem_mat_iff.mp he
    show toRealMat (Fin.append Z.I_error.inf (fun _ : Fin 1 => fun _ => zero) :
        Mat 𝕋 (n + 1) (n + 1)) i j ≤ _
      ∧ _ ≤ toRealMat (Fin.append Z.I_error.sup (fun _ : Fin 1 => fun _ => zero) :
        Mat 𝕋 (n + 1) (n + 1)) i j
    rw [hrow, hrow]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact h i j
    · simp only [Fin.append_right]; exact ⟨le_rfl, le_rfl⟩
  · -- the sum, row by row
    show toRealMat (Fin.append Z.c (fun _ : Fin 1 => fun _ => zero) : Mat 𝕋 (n + 1) (n + 1))
        + ∑ k, β k • toRealMat (Fin.append (Z.G k) (fun _ : Fin 1 => fun _ => zero) :
          Mat 𝕋 (n + 1) (n + 1)) + _
      = (Fin.append (toRealMat Z.c + ∑ k, β k • toRealMat (Z.G k) + e)
        fun _ : Fin 1 => fun _ => 0 : Mat ℝ (n + 1) (n + 1))
    simp only [hrow]
    funext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Fin.append_left]
    · simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Fin.append_right, smul_zero,
        Finset.sum_const_zero, add_zero]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

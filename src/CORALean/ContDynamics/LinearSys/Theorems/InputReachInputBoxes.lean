module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntegral
public import CORALean.ContDynamics.LinearSys.Theorems.InputReachImageAdd
public import CORALean.ContSet.Interval.Float.Operations.MaterialiseMat
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The input `B (u_c + G_U β)` split into its center and its generators, each in a float box

For `u(t) ∈ ⟨u_c, G_U⟩` through `B`, the constant input `u₀ = B u_c` and the generators
`M = B G_U` lie in the boxes the zonotope reach computes from the floats, and what the input
reaches within `t` is `∫₀ᵗ e^{σA} dσ u₀` plus a point the centered input `M β`, `β ∈ [-1, 1]ᵖ`,
reaches.

## Inputs
* `sys` – linear system
* `Bm` – float input matrix
* `uc` – float center of the input set
* `GU` – float generators of the input set

## Hypotheses
* none

## Conclusion
* there are `u₀` and `M` in the two boxes, and every point the input reaches splits
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k p : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.inputReach_inputBoxes (sys : LinearSys 𝕋 n) (Bm : Mat 𝕋 n k) (uc : Vec 𝕋 k)
    (GU : Mat 𝕋 k p) : -- --- CONCL ---
    ∃ u₀ ∈ (⟨matMulDown Bm fun j _ => uc j, matMulUp Bm fun j _ => uc j⟩ :
        Interval (Mat 𝕋 n 1)).materialiseMat.toSet,
      ∃ M ∈ (⟨matMulDown Bm GU, matMulUp Bm GU⟩ : Interval (Mat 𝕋 n p)).materialiseMat.toSet,
        ∀ t : ℝ, 0 ≤ t → ∀ y ∈ sys.inputReach (S := ExactSet)
          ((fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1) t,
          ∃ y₀ ∈ sys.inputReach (S := ExactSet) ((fun β => M *ᵥ β) '' Set.Icc (-1) 1) t,
            y = Real.MatExp.expIntegral (toRealMat sys.A) t *ᵥ (fun l => u₀ l 0) + y₀
    := by -- --- PROOF ---
  set u0r : Mat ℝ n 1 := fun l _ => (toRealMat Bm *ᵥ toRealVec uc) l with hu0r
  set Mr : Mat ℝ n p := toRealMat Bm * toRealMat GU with hMr
  set V := (fun β => Mr *ᵥ β) '' Set.Icc (-1) 1 with hV
  have hbdd : Bornology.IsBounded V :=
    (isCompact_Icc.image (Matrix.mulVecLin Mr).continuous_of_finiteDimensional).isBounded
  refine ⟨u0r, ?_, Mr, ?_, fun t ht y hy => ?_⟩
  · rw [Interval.materialiseMat_eq]
    exact Interval.mem_mat_iff.mpr fun l c => ⟨dotDown_le (Bm l) fun j => uc j,
      le_dotUp (Bm l) fun j => uc j⟩
  · rw [Interval.materialiseMat_eq]
    exact Interval.mem_mat_iff.mpr fun l c => ⟨dotDown_le (Bm l) fun j => GU j c,
      le_dotUp (Bm l) fun j => GU j c⟩
  · -- the input set is the shifted centered one
    have hUeq : (fun β => toRealMat Bm *ᵥ (toRealVec uc + toRealMat GU *ᵥ β)) '' Set.Icc (-1) 1
        = (fun z => (fun l => u0r l 0) + z) '' V := by
      simp only [hV, Set.image_image]
      refine Set.image_congr fun β _ => ?_
      rw [Matrix.mulVec_add, hMr, ← Matrix.mulVec_mulVec]
    rw [hUeq, sys.inputReach_image_add hbdd ht] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    exact ⟨y₀, hy₀, rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

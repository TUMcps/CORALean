module

public import CORALean.ContDynamics.LinearSys.Operations.SampledDistanceFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpBallFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpAugmented
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.AbsEntryLeNorm

@[expose] public section

/-!
# The distance of computed sampled matrices bounds the true one

Every entry of `S = [Ad Md]` lies within `LinearSys.sampledDistanceFloat` of the entry of the exact
sampled matrices `[e^{AΔt}, (∫₀^{Δt} e^{As} ds) M]`.

## Inputs
* `A` – system matrix
* `M` – the matrix of the constant terms
* `Δt` – time step
* `S` – the computed first rows
* `d` – the distance

## Hypotheses
* `hd` – the distance exists

## Conclusion
* `|Ad - e^{AΔt}| ≤ d` and `|Md - T M| ≤ d` in every entry
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Real CORALean.Float Matrix NormedSpace FloatOps SoundFloatArithmetic

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a matrix from the norm of its balanced form. -/
private theorem aux_abs_entry_le {m : ℕ} {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (M : Mat ℝ m m)
    {r : ℝ} (hM : ‖Real.MatExp.scaleConj s M‖ ≤ r) (i j : Fin m) : -- --- CONCL ---
    |M i j| ≤ r * s i / s j := by -- --- PROOF ---
  have h := le_trans (abs_entry_le_norm _ i j) hM
  have he : Real.MatExp.scaleConj s M i j = (s i)⁻¹ * M i j * s j := by
    simp [Real.MatExp.scaleConj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [he, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hs i)), abs_of_pos (hs j)] at h
  rw [le_div_iff₀ (hs j)]
  have := mul_le_mul_of_nonneg_left h (hs i).le
  rwa [show s i * ((s i)⁻¹ * |M i j| * s j) = |M i j| * s j by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul], mul_comm (s i)] at this

/-- The augmented matrix, block by block. -/
private theorem aux_augmented (A : Mat 𝕋 n n) (M : Mat 𝕋 n q) :
    toRealMat (LinearSys.step_augmentedMatrixFloat A M)
      = reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (toRealMat A) (toRealMat M) 0 0) := by
  ext i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;>
    simp [toRealMat, LinearSys.step_augmentedMatrixFloat, toReal_zero]

/-- Reindexing commutes with the exponential. -/
private theorem aux_exp_reindex (X : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) : -- --- CONCL ---
    exp (reindex finSumFinEquiv finSumFinEquiv X)
      = reindex finSumFinEquiv finSumFinEquiv (exp X) := by -- --- PROOF ---
  have h := map_exp (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := q)))
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := q))).toLinearMap) X
  simp only [Matrix.coe_reindexAlgEquiv] at h
  exact h.symm


-- =======================================  MAIN THEOREM  ======================================= --

/-- Computed sampled matrices lie within the stated distance of the exact ones. -/
theorem LinearSys.sampledDistanceFloat_sound (A : Mat 𝕋 n n) (M : Mat 𝕋 n q) (Δt : 𝕋)
    (S : Mat 𝕋 n (n + q)) {d : 𝕋}
    (hd : d ∈ LinearSys.sampledDistanceFloat A M Δt S) : -- --- CONCL ---
    (∀ i j, |toReal (S i (Fin.castAdd q j)) - exp (toReal Δt • toRealMat A) i j| ≤ toReal d)
    ∧ ∀ i j, |toReal (S i (Fin.natAdd n j))
        - (Real.MatExp.expIntegral (toRealMat A) (toReal Δt) * toRealMat M) i j|
      ≤ toReal d := by -- --- PROOF ---
  -- 1. the guards and the ball of the augmented exponential
  unfold LinearSys.sampledDistanceFloat at hd
  dsimp only at hd
  split at hd
  · simp at hd
  rename_i hg
  rw [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, List.all_eq_true] at hg
  set B := LinearSys.step_augmentedMatrixFloat A M with hB
  set s := (MatExp.balanceScalesFloat (LinearSys.step_filledFloat B Δt)).sup with hsdef
  have hΔt : 0 ≤ toReal Δt := by simpa [toReal_zero] using toReal_le_of_le hg.1
  have hs : ∀ k, 0 < toReal (s k) := fun k => by
    simpa [toReal_zero] using toReal_lt_of_ltStrict (hg.2 k (List.mem_finRange k))
  obtain ⟨p, hp, rfl⟩ := Option.mem_map.mp hd
  have hball := MatExp.norm_scaleConj_exp_sub_le_expBallFloat B hs hΔt p hp
  -- 2. every entry of the first rows is within the bound
  have key : ∀ (i : Fin n) (k : Fin (n + q)),
      |toReal (S i k) - exp (toReal Δt • toRealMat B) (Fin.castAdd q i) k|
        ≤ toReal (maximumOver fun i : Fin n => maximumOver fun k : Fin (n + q) =>
          addUp (maximum (subUp (S i k) (p.1 (Fin.castAdd q i) k))
              (subUp (p.1 (Fin.castAdd q i) k) (S i k)))
            (divUp (mulUp p.2 (s (Fin.castAdd q i))) (s k))) := by
    intro i k
    -- below the entry's own bound, which is below the largest one
    refine le_trans ?_ (le_trans (le_maximumOver (fun k : Fin (n + q) => _) k)
      (le_maximumOver (fun i : Fin n => maximumOver fun k : Fin (n + q) => _) i))
    have h1 : |toReal (S i k) - toReal (p.1 (Fin.castAdd q i) k)|
        ≤ toReal (maximum (subUp (S i k) (p.1 (Fin.castAdd q i) k))
          (subUp (p.1 (Fin.castAdd q i) k) (S i k))) := by
      rw [toReal_maximum, abs_le']
      refine ⟨le_trans (sub_le_subUp _ _) (le_max_left _ _), ?_⟩
      rw [neg_sub]
      exact le_trans (sub_le_subUp _ _) (le_max_right _ _)
    -- the exponential is within `r sᵢ / sₖ` of the center of the ball, rounded up
    have h2 := aux_abs_entry_le hs _ hball (Fin.castAdd q i) k
    have h3 : toReal p.2 * toReal (s (Fin.castAdd q i)) / toReal (s k)
        ≤ toReal (divUp (mulUp p.2 (s (Fin.castAdd q i))) (s k)) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mulUp _ _) (hs k).le)
        (div_le_divUp _ _ (hs k))
    have h4 : |exp (toReal Δt • toRealMat B) (Fin.castAdd q i) k
          - toReal (p.1 (Fin.castAdd q i) k)|
        ≤ toReal (divUp (mulUp p.2 (s (Fin.castAdd q i))) (s k)) := le_trans h2 h3
    -- the triangle inequality over the center
    have h5 := abs_sub_le (toReal (S i k)) (toReal (p.1 (Fin.castAdd q i) k))
      (exp (toReal Δt • toRealMat B) (Fin.castAdd q i) k)
    rw [abs_sub_comm (toReal (p.1 (Fin.castAdd q i) k))] at h5
    exact le_trans h5 (le_trans (add_le_add h1 h4) (add_le_addUp _ _))
  -- 3. the blocks of the augmented exponential
  have hexp : exp (toReal Δt • toRealMat B)
      = reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (exp (toReal Δt • toRealMat A))
            (Real.MatExp.expIntegral (toRealMat A) (toReal Δt) * toRealMat M) 0 1) := by
    rw [← Real.MatExp.exp_augmented, ← aux_exp_reindex, hB, aux_augmented]
    rfl
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := key i (Fin.castAdd q j)
    rwa [hexp, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁] at h
  · have h := key i (Fin.natAdd n j)
    rwa [hexp, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂] at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

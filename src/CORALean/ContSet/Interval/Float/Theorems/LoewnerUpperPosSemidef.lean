module

public import CORALean.ContSet.Interval.Float.Operations.LoewnerUpper
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# `Interval.loewnerUpper` is above every symmetric matrix of the box

`D - S` is symmetric and diagonally dominant with a nonnegative diagonal: beside the diagonal its
entries are at most the distances to the bounds, which the diagonal holds.

## Inputs
* `I` – square interval matrix
* `S` – matrix of the box

## Hypotheses
* `hS` – `S` lies in the box
* `hT` – `S` is symmetric

## Conclusion
* the difference is positive semidefinite
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A symmetric matrix whose diagonal holds the bounds of its other entries is positive
semidefinite. -/
private theorem aux_dominant {E : Mat ℝ n n} {ρ : Fin n → Fin n → ℝ} (hsym : Eᵀ = E)
    (hoff : ∀ i j, i ≠ j → |E i j| ≤ ρ i j) (hdiag : ∀ i, ∑ j ∈ Finset.univ.erase i, ρ i j ≤ E i i)
    : -- --- CONCL ---
    E.PosSemidef := by -- --- PROOF ---
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsym]
  -- each row: the diagonal against `|x_i x_j| ≤ (x_i² + x_j²) / 2`
  have hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| * ((x i ^ 2 - x j ^ 2) / 2)
      ≤ x i * ∑ j, E i j * x j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.univ.erase i, |E i j| * x i ^ 2 ≤ x i * (E i i * x i) := by
      rw [← Finset.sum_mul]
      have := (Finset.sum_le_sum fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm).trans
        (hdiag i)
      nlinarith [sq_nonneg (x i)]
    have h2 : ∑ j ∈ Finset.univ.erase i, |E i j| * ((x i ^ 2 - x j ^ 2) / 2)
        ≤ ∑ j ∈ Finset.univ.erase i, (|E i j| * x i ^ 2 + x i * (E i j * x j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := neg_abs_le (E i j * (x i * x j))
      rw [abs_mul, abs_mul] at this
      nlinarith [abs_nonneg (E i j), sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    rw [Finset.sum_add_distrib] at h2
    linarith
  -- the squares cancel over all rows, `E` being symmetric
  have hzero : ∑ i, ∑ j ∈ Finset.univ.erase i, |E i j| * ((x i ^ 2 - x j ^ 2) / 2) = 0 := by
    have hfull : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| * ((x i ^ 2 - x j ^ 2) / 2)
        = ∑ j, |E i j| * ((x i ^ 2 - x j ^ 2) / 2) := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp
    have hs : ∀ i j, E i j = E j i := fun i j => (congrFun (congrFun hsym j) i).symm ▸ rfl
    simp only [hfull]
    have hflip : ∑ i, ∑ j, |E i j| * ((x i ^ 2 - x j ^ 2) / 2)
        = -∑ i, ∑ j, |E i j| * ((x i ^ 2 - x j ^ 2) / 2) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs j i]
      ring
    linarith
  simp only [star_trivial, dotProduct, mulVec]
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.loewnerUpper_posSemidef (I : Interval (Mat 𝕋 n n)) {S : Mat ℝ n n}
    (hS : S ∈ I.toSet) (hT : Sᵀ = S) : -- --- CONCL ---
    (toRealMat I.loewnerUpper - S).PosSemidef := by -- --- PROOF ---
  simp only [Interval.loewnerUpper, Interval.materialiseMat_eq]
  set m : Mat 𝕋 n n := (Interval.point (Interval.step_symmetricCenter I)).inf with hm
  have hmsym : ∀ i j, m i j = m j i := by
    intro i j
    simp only [hm, Interval.point, Interval.step_symmetricCenter]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h.le, if_neg (not_le.mpr h)]
    · rfl
    · rw [if_neg (not_le.mpr h), if_pos h.le]
  have hSsym : ∀ i j, S i j = S j i := fun i j => congrFun (congrFun hT j) i
  -- the distance of an entry to the bounds
  set ρ : Fin n → Fin n → 𝕋 := fun i j =>
    maximum (subUp (I.sup i j) (m i j)) (subUp (m i j) (I.inf i j)) with hρ
  have hd : ∀ i j, |toReal (m i j) - S i j| ≤ toReal (ρ i j) := by
    intro i j
    have h := hS (i, j)
    have h1 : toReal (I.inf i j) ≤ S i j := h.1
    have h2 : S i j ≤ toReal (I.sup i j) := h.2
    simp only [hρ, toReal_maximum]
    have h3 := sub_le_subUp (I.sup i j) (m i j)
    have h4 := sub_le_subUp (m i j) (I.inf i j)
    rw [abs_le]
    have h5 := le_max_left (toReal (subUp (I.sup i j) (m i j)))
      (toReal (subUp (m i j) (I.inf i j)))
    have h6 := le_max_right (toReal (subUp (I.sup i j) (m i j)))
      (toReal (subUp (m i j) (I.inf i j)))
    exact ⟨by linarith, by linarith⟩
  refine aux_dominant (ρ := fun i j => toReal (ρ i j)) ?_ (fun i j hij => ?_) fun i => ?_
  · -- symmetric
    ext i j
    simp only [transpose_apply, Matrix.sub_apply, toRealMat]
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [if_neg h.symm, if_neg h, hmsym j i, hSsym j i]
  · -- beside the diagonal
    simp only [Matrix.sub_apply, toRealMat, if_neg hij]
    exact hd i j
  · -- the diagonal holds the distances of its row
    simp only [Matrix.sub_apply, toRealMat, if_true]
    have h1 := add_le_addUp (m i i) (sumUp (ρ i))
    have h2 := sum_le_sumUp (ρ i)
    have h3 := (abs_le.mp (hd i i)).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

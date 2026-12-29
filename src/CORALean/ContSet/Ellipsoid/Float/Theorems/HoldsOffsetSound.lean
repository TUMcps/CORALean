module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import CORALean.ContSet.Ellipsoid.Real.Theorems.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# An offset that an ellipsoid is found to reach is reached

## Inputs
* `Q` – the shape matrix
* `d` – the offset from the center

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* `Q` is positive semi-definite and every direction has `(lᵀ d)² ≤ lᵀ Q l`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.holdsOffset_sound {Q : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (h : Ellipsoid.holdsOffset Q d = true) : -- --- CONCL ---
    (Q.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧ ∀ l : Fin n → ℝ,
      (l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 ≤ l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) := by -- --- PROOF ---
  simp only [Ellipsoid.holdsOffset, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨hs, h⟩ := h
  have key : ∀ l : Fin n → ℝ,
      (l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 ≤ l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) := fun l => by
    have := negativeDirection_eq_none (fun i j => by simp only [hs i j]; ring) h l
    -- the form of the difference is the difference of the forms
    have he : ∑ i, ∑ j, l i * ((Q i j - d i * d j : ℚ) : ℝ) * l j =
        l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) - (l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 := by
      have hd : (l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 =
          ∑ i, ∑ j, l i * (d i : ℝ) * (l j * (d j : ℝ)) := by
        rw [sq, dotProduct, Finset.sum_mul_sum]
      rw [hd]
      simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    linarith [he ▸ this]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun l => ?_, key⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs i j]
  · simpa using (sq_nonneg _).trans (key l)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

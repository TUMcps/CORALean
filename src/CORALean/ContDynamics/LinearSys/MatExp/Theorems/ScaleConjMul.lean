module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic

@[expose] public section

/-!
# The diagonal similarity of a product

`S⁻¹ (M N) S = (S⁻¹ M S) (S⁻¹ N S)`, so balanced norms are submultiplicative.

## Inputs
* `s` – scales
* `M` – left factor
* `N` – right factor

## Hypotheses
* `hs` – no scale is zero

## Conclusion
* the similarity of the product is the product of the similarities
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.scaleConj_mul {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (M N : Mat ℝ n n) : -- --- CONCL ---
    MatExp.scaleConj s (M * N)
      = MatExp.scaleConj s M * MatExp.scaleConj s N := by -- --- PROOF ---
  have h1 : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i))
  unfold MatExp.scaleConj
  calc diagonal (fun i => (s i)⁻¹) * (M * N) * diagonal s
      = diagonal (fun i => (s i)⁻¹) * M * (diagonal s * diagonal (fun i => (s i)⁻¹)) * N
          * diagonal s := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

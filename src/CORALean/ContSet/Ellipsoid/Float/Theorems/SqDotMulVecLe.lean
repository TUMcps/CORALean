module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# Cauchy-Schwarz for a positive semi-definite form

## Inputs
* `M` – a matrix
* `l` – a direction
* `y` – a vector

## Hypotheses
* `hM` – `M` is positive semi-definite

## Conclusion
* the square of `lᵀ M y` is at most the product of the two forms `lᵀ M l` and `yᵀ M y`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.sq_dot_mulVec_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (l y : Fin n → ℝ) : -- --- CONCL ---
    (l ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (l ⬝ᵥ (M *ᵥ l)) * (y ⬝ᵥ (M *ᵥ y)) := by -- --- PROOF ---
  have hsym : y ⬝ᵥ (M *ᵥ l) = l ⬝ᵥ (M *ᵥ y) := by
    have ht : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  have h : ∀ t : ℝ, 0 ≤ (y ⬝ᵥ (M *ᵥ y)) * (t * t) + (-2 * (l ⬝ᵥ (M *ᵥ y))) * t +
      l ⬝ᵥ (M *ᵥ l) := fun t => by
    have := hM.dotProduct_mulVec_nonneg (l - t • y)
    simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym] at this
    linarith
  have := discrim_le_zero h
  simp only [discrim] at this
  nlinarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

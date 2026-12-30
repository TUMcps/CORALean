module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The form of the matrix of a quadratic function

## Inputs
* `c` – the center or constant
* `h` – number of generators
* `P` – the inverse
* `x` – a point

## Hypotheses
* none

## Conclusion
* its form at `(1, x)` is `c - 2 hᵀ x + xᵀ P x`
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

theorem Ellipsoid.homogeneousForm_eq (c : ℚ) (h : Fin n → ℚ) (P : Matrix (Fin n) (Fin n) ℚ)
    (x : Fin n → ℝ) : -- --- CONCL ---
    Fin.cons 1 x ⬝ᵥ ((Ellipsoid.homogeneousForm c h P).map (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) =
      c - 2 * ((fun i => (h i : ℝ)) ⬝ᵥ x) +
        x ⬝ᵥ (P.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by -- --- PROOF ---
  have h0 : ((Ellipsoid.homogeneousForm c h P).map (Rat.cast : ℚ → ℝ) *ᵥ Fin.cons 1 x) =
      Fin.cons ((c : ℝ) - (fun i => (h i : ℝ)) ⬝ᵥ x)
        fun i => -(h i : ℝ) + (P.map (Rat.cast : ℚ → ℝ) *ᵥ x) i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mulVec, dotProduct, Fin.sum_univ_succ, Ellipsoid.homogeneousForm, sub_eq_add_neg]
    · simp [mulVec, dotProduct, Fin.sum_univ_succ, Ellipsoid.homogeneousForm]
  rw [h0]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, mul_add,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have : ∑ i, x i * (h i : ℝ) = ∑ i, (h i : ℝ) * x i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-!
# Matrices that agree give forms that agree

## Inputs
* `tol` – tolerance
* `X` – see the definition
* `Y` – see the definition
* `l` – a direction

## Hypotheses
* `h` – the check passes

## Conclusion
* every value `lᵀ X l` is within `tol (1 + Σ |Y|) (Σ |l|)²` of `lᵀ Y l`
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

theorem Ellipsoid.checkClose_sound {tol : ℚ} {X Y : Matrix (Fin n) (Fin n) ℚ}
    (h : Ellipsoid.checkClose tol X Y = true) (l : Fin n → ℝ) : -- --- CONCL ---
    |l ⬝ᵥ (X.map (Rat.cast : ℚ → ℝ) *ᵥ l) - l ⬝ᵥ (Y.map (Rat.cast : ℚ → ℝ) *ᵥ l)| ≤
      ((tol * (1 + ∑ i, ∑ j, |Y i j|) : ℚ) : ℝ) * (∑ i, |l i|) ^ 2 := by -- --- PROOF ---
  simp only [Ellipsoid.checkClose, decide_eq_true_eq] at h
  set e : ℚ := tol * (1 + ∑ i, ∑ j, |Y i j|) with he
  have hsum : ∀ M : Matrix (Fin n) (Fin n) ℝ, l ⬝ᵥ (M *ᵥ l) = ∑ i, ∑ j, l i * M i j * l j := by
    intro M
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hij : |((X i j : ℚ) : ℝ) - (Y i j : ℝ)| ≤ (e : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr (h i j)
    simpa only [Rat.cast_abs, Rat.cast_sub] using this
  have : l i * (X.map (Rat.cast : ℚ → ℝ)) i j * l j - l i * (Y.map (Rat.cast : ℚ → ℝ)) i j * l j =
      l i * (((X i j : ℚ) : ℝ) - (Y i j : ℝ)) * l j := by
    simp only [map_apply]; ring
  rw [this, abs_mul, abs_mul]
  calc |l i| * |((X i j : ℚ) : ℝ) - (Y i j : ℝ)| * |l j| ≤ |l i| * (e : ℝ) * |l j| := by gcongr
    _ = (e : ℝ) * (|l i| * |l j|) := by ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

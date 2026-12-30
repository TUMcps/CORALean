module

public import CORALean.ContSet.Zonotope.Float.Operations.CheckOrthVectors
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Vectors that pass the check are orthonormal and orthogonal to the generators

## Inputs
* `h` – number of generators
* `k` – number of vectors
* `tol` – tolerance
* `G` – the generators
* `V` – the claimed vectors

## Hypotheses
* `hc` – the check passes

## Conclusion
* there are `n - h` vectors, their scalar products are those of an orthonormal family up to `tol`,
  and no point of the generators' span moves along them by more than the factors times `tol`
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

theorem Zonotope.checkOrthVectors_sound {h k : ℕ} {tol : ℚ} {G : Fin h → Fin n → ℚ}
    {V : Fin k → Fin n → ℚ} (hc : Zonotope.checkOrthVectors tol G V = true) : -- --- CONCL ---
    k = n - h ∧
      (∀ i j, |(fun x => (V i x : ℝ)) ⬝ᵥ (fun x => (V j x : ℝ)) - if i = j then 1 else 0| ≤ tol) ∧
      ∀ i (β : Fin h → ℝ), (∀ l, |β l| ≤ 1) →
        |(fun x => (V i x : ℝ)) ⬝ᵥ fun x => ∑ l, β l * (G l x : ℝ)| ≤
          ∑ l, (tol : ℝ) * (1 + ∑ x, |(G l x : ℝ)|) := by -- --- PROOF ---
  simp only [Zonotope.checkOrthVectors, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hk, hon⟩, horth⟩ := hc
  refine ⟨hk, fun i j => ?_, fun i β hβ => ?_⟩
  · have := (Rat.cast_le (K := ℝ)).mpr (hon i j)
    simpa [dotProduct, apply_ite (Rat.cast : ℚ → ℝ)] using this
  · have e : ((fun x => (V i x : ℝ)) ⬝ᵥ fun x => ∑ l, β l * (G l x : ℝ)) =
        ∑ l, β l * ((V i ⬝ᵥ G l : ℚ) : ℝ) := by
      simp only [dotProduct, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have := (Rat.cast_le (K := ℝ)).mpr (horth i l)
    simp only [Rat.cast_abs, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sum] at this
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hβ l)).trans this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

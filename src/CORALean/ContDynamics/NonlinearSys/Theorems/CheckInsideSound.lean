module

public import CORALean.ContDynamics.NonlinearSys.Operations.CheckInside
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Every state near an accepted one lies in the polytope

## Inputs
* `tol` – tolerance
* `C` – rows of the polytope
* `d` – their offsets
* `x` – state

## Hypotheses
* `h` – the check accepts

## Conclusion
* every real state within `tol` of `x` in every coordinate satisfies `C z ≤ d`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.checkInside_sound {tol : ℚ} {C : Fin k → Fin n → ℚ} {d : Fin k → ℚ}
    {x : Fin n → ℚ} (h : NonlinearSys.checkInside tol C d x = true) : -- --- CONCL ---
    ∀ z : Fin n → ℝ, (∀ j, |z j - x j| ≤ tol) → ∀ i,
      (∑ j, (C i j : ℝ) * z j) ≤ d i := by -- --- PROOF ---
  intro z hz i
  have hi := (Rat.cast_le (K := ℝ)).mpr ((of_decide_eq_true h) i)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs] at hi
  -- the error of a row is at most `tol` times the sum of its absolute values
  have herr : ∑ j, (C i j : ℝ) * (z j - x j) ≤ tol * ∑ j, |(C i j : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm (tol : ℝ)]
    exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
  have hsplit : ∑ j, (C i j : ℝ) * z j
      = ∑ j, (C i j : ℝ) * x j + ∑ j, (C i j : ℝ) * (z j - x j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_add, add_sub_cancel]
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

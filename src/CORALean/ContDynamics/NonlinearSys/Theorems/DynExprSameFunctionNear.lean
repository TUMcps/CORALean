module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Rational numbers found to agree do as real numbers

A tolerance that is negative counts as zero.

## Inputs
* `t` – the tolerance
* `a` – the first number
* `b` – the second number

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* the two differ by at most the tolerance, absolutely or relative to the smaller magnitude
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.sameFunction_near {t a b : ℚ} (h : step_near t a b = true) : -- --- CONCL ---
    |(a : ℝ) - b| ≤ max (t : ℝ) 0 ∨
      |(a : ℝ) - b| ≤ max (t : ℝ) 0 * min |(a : ℝ)| |(b : ℝ)| := by -- --- PROOF ---
  simp only [step_near, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact Or.inl (le_max_of_le_left (by exact_mod_cast h))
  · refine Or.inr (le_trans (b := (t : ℝ) * min |(a : ℝ)| |(b : ℝ)|) (by exact_mod_cast h) ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_min (abs_nonneg _) (abs_nonneg _))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

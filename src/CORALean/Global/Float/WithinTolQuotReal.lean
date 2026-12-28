module

public import CORALean.Global.Float.WithinTolQuot
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# What `withinTolQuot` answers, at the reals

At the reals the test is exactly: within `tol` absolutely, or within `tol` times the smaller
magnitude, or equal. The rounding of a float run is not covered.

## Inputs
* `tol` – tolerance
* `a` – first number
* `b` – second number

## Hypotheses
* none

## Conclusion
* the answer is true exactly on the three cases
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem withinTolQuot_iff (tol a b : ℝ) : -- --- CONCL ---
    withinTolQuot tol a b = true ↔
      |a - b| ≤ tol ∨ (0 < min |a| |b| ∧ |a - b| ≤ tol * min |a| |b|) ∨ a = b := by -- --- PROOF ---
  change (decide (max (a + -b) (-(a + -b)) ≤ tol)
    || (!decide (min (max a (-a)) (max b (-b)) ≤ 0)
      && decide (max (a + -b) (-(a + -b)) / min (max a (-a)) (max b (-b)) ≤ tol))
    || (decide (a ≤ b) && decide (b ≤ a))) = true ↔ _
  have habs : ∀ x : ℝ, max x (-x) = |x| := fun _ => rfl
  simp only [habs, ← sub_eq_add_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_le, or_assoc, le_antisymm_iff (a := a)]
  -- a quotient by a positive number is a product
  refine or_congr_right (or_congr_left (and_congr_right fun h => ?_))
  exact div_le_iff₀ h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

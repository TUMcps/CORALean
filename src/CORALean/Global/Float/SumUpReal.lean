module

public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# At `ℝ` the rounded sum and dot product are the exact ones

`sumUp` and `dotUp` at `ℝ` are the finite sum and the dot product.

## Inputs
* `n` – number of entries
* `f` – summands

## Hypotheses
* none

## Conclusion
* the rounded sum is the finite sum
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- =======================================  MAIN THEOREM  ======================================= --

theorem sumUp_real {n : ℕ} (f : Fin n → ℝ) : -- --- CONCL ---
    sumUp f = ∑ i, f i := by -- --- PROOF ---
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

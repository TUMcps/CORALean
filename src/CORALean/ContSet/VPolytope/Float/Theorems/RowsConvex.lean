module

public import CORALean.ContSet.VPolytope.Real.Operations.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# A polytope of rational vertices is convex

## Inputs
* `V` – the vertices

## Hypotheses
none

## Conclusion
* the polytope is convex
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem VPolytope.rows_convex (V : List (Fin n → ℚ)) : -- --- CONCL ---
    Convex ℝ (Real.VPolytope.ofRows V).toSet := by -- --- PROOF ---
  rintro _ ⟨α, hα, hα1, rfl⟩ _ ⟨γ, hγ, hγ1, rfl⟩ a b ha hb hab
  refine ⟨fun j => a * α j + b * γ j,
    fun j => add_nonneg (mul_nonneg ha (hα j)) (mul_nonneg hb (hγ j)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hα1, hγ1]
    simpa using hab
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [add_smul, mul_smul, mul_smul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

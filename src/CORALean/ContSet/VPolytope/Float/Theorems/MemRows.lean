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
# A point of a polytope of rational vertices, coordinate by coordinate

## Inputs
* `V` – the vertices
* `x` – the point

## Hypotheses
* `h` – the point is in the polytope

## Conclusion
* it is a convex combination of the vertices in every coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem VPolytope.mem_rows {V : List (Fin n → ℚ)} {x : Vec ℝ n}
    (h : x ∈ (Real.VPolytope.ofRows V).toSet) : -- --- CONCL ---
    ∃ α : Fin V.length → ℝ, (∀ j, 0 ≤ α j) ∧ ∑ j, α j = 1 ∧
      ∀ i, x i = ∑ j, α j * V[j] i := by -- --- PROOF ---
  obtain ⟨α, hα, hα1, rfl⟩ := h
  refine ⟨α, hα, hα1, fun i => ?_⟩
  change (∑ j : Fin V.length, α j • fun i => (V[j] i : ℝ)) i = _
  rw [Finset.sum_apply]
  rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

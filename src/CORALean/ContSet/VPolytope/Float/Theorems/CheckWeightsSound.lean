module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckWeights
public import CORALean.ContSet.VPolytope.Real.VPolytope
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import CORALean.ContSet.VPolytope.Real.Operations.Basic

@[expose] public section

/-!
# Weights that pass the check place the point in the hull

## Inputs
* `tol` – tolerance per coordinate
* `V` – the vertices
* `x` – the point
* `β` – the weights

## Hypotheses
* `h` – the check passes

## Conclusion
* a point of the polytope of the vertices lies within `tol` of `x` in every coordinate
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem VPolytope.checkWeights_sound {tol : ℚ} {V : List (Fin n → ℚ)} {x : Fin n → ℚ}
    {β : List ℚ} (h : VPolytope.checkWeights tol V x β = true) : -- --- CONCL ---
    ∃ y ∈ (Real.VPolytope.ofRows V).toSet, ∀ i, |y i - x i| ≤ tol := by -- --- PROOF ---
  simp only [VPolytope.checkWeights, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hs⟩, ht⟩ := h
  -- a missing weight is zero, so every weight is nonnegative
  have hg : ∀ j : ℕ, 0 ≤ β.getD j 0 := fun j => by
    rw [List.getD_eq_getElem?_getD]
    rcases hj : β[j]? with _ | b
    · simp
    · simpa using h0 b (List.mem_of_getElem? hj)
  have hs' : (0 : ℝ) < VPolytope.weightSum V β := by exact_mod_cast hs
  -- the point of the normalized weights
  refine ⟨fun i => ∑ j : Fin V.length, ((β.getD j 0 : ℚ) : ℝ) / VPolytope.weightSum V β * V[j] i,
    ⟨fun j => ((β.getD j 0 : ℚ) : ℝ) / VPolytope.weightSum V β,
      fun j => div_nonneg (by exact_mod_cast hg j) hs'.le, ?_, ?_⟩, fun i => ?_⟩
  · change ∑ j : Fin V.length, ((β.getD j 0 : ℚ) : ℝ) / VPolytope.weightSum V β = 1
    rw [← Finset.sum_div, div_eq_one_iff_eq hs'.ne']
    simp [VPolytope.weightSum]
  · funext i
    simp [Real.VPolytope.ofRows, Finset.sum_apply]
    rfl
  -- its distance from `x` is the checked residual over the mass
  · have e : (∑ j : Fin V.length, ((β.getD j 0 : ℚ) : ℝ) / VPolytope.weightSum V β * V[j] i) - x i
        = ((VPolytope.weightedVertices V β i - VPolytope.weightSum V β * x i : ℚ) : ℝ) /
          VPolytope.weightSum V β := by
      rw [eq_div_iff hs'.ne', sub_mul, Finset.sum_mul]
      push_cast [VPolytope.weightedVertices]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by field_simp
      · ring
    rw [e, abs_div, abs_of_pos hs', div_le_iff₀ hs']
    have := (Rat.cast_le (K := ℝ)).mpr (ht i)
    rw [Rat.cast_abs, Rat.cast_mul] at this
    exact this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

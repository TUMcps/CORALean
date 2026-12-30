module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckFar
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckWeightsSound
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
public import CORALean.ContSet.VPolytope.Float.Theorems.RowsConvex
public import CORALean.ContSet.VPolytope.Float.Theorems.MemRows

@[expose] public section

/-!
# A point that passes the check is far from the union

## Inputs
* `d` – distance
* `v` – the point
* `Q` – the union
* `L` – the directions

## Hypotheses
* `h` – the check passes
* `hd` – the distance is nonnegative

## Conclusion
* every point of `Q` has at least the Euclidean distance `d` from `v`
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

set_option maxHeartbeats 400000 in -- casts of nested list sums
theorem VPolytope.checkFar_sound {d : ℚ} {v : Fin n → ℚ} {Q : List (List (Fin n → ℚ))}
    {L : List (List ℚ)} (h : VPolytope.checkFar d v Q L = true) (hd : 0 ≤ d) {y : Vec ℝ n}
    (hy : y ∈ Real.VPolytope.rowsUnion Q) : -- --- CONCL ---
    (d : ℝ) ^ 2 ≤ ∑ i, ((v i : ℝ) - y i) ^ 2 := by -- --- PROOF ---
  simp only [VPolytope.checkFar, decide_eq_true_eq] at h
  obtain ⟨q, hq⟩ := hy
  obtain ⟨h1, h2⟩ := h q
  obtain ⟨α, hα, hα1, ey⟩ := VPolytope.mem_rows hq
  set l : Fin n → ℚ := fun i => (L.getD q []).getD i 0 with hl
  -- every vertex lies at least `d` beyond the point
  have hb : ∀ b : Fin Q[q].length, (d : ℝ) ≤ ∑ i, (l i : ℝ) * ((v i : ℝ) - Q[q][b] i) := fun b => by
    have := h2 b
    simp only [dotProduct, Pi.sub_apply] at this
    exact_mod_cast this
  -- so does every point of the piece
  have hy' : (d : ℝ) ≤ ∑ i, (l i : ℝ) * ((v i : ℝ) - y i) := by
    have e : ∑ i, (l i : ℝ) * ((v i : ℝ) - y i) =
        ∑ b, α b * ∑ i, (l i : ℝ) * ((v i : ℝ) - Q[q][b] i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (v i : ℝ) - y i = ∑ b, α b * ((v i : ℝ) - Q[q][b] i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα1, one_mul, ey i]
      rw [this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    calc (d : ℝ) = ∑ b, α b * (d : ℝ) := by rw [← Finset.sum_mul, hα1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hb b) (hα b)
  -- Cauchy-Schwarz with a direction of length at most one
  have hl1 : ∑ i, (l i : ℝ) ^ 2 ≤ 1 := by exact_mod_cast h1
  calc (d : ℝ) ^ 2 ≤ (∑ i, (l i : ℝ) * ((v i : ℝ) - y i)) ^ 2 :=
        pow_le_pow_left₀ (by exact_mod_cast hd) hy' 2
    _ ≤ (∑ i, (l i : ℝ) ^ 2) * ∑ i, ((v i : ℝ) - y i) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ i, ((v i : ℝ) - y i) ^ 2 :=
        mul_le_mul_of_nonneg_right hl1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := one_mul _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

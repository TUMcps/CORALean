module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckSeparated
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
# Unions that pass the check do not overlap

## Inputs
* `tol` – tolerance along the directions
* `R`, `Q` – the unions
* `L` – the directions

## Hypotheses
* `h` – the check passes

## Conclusion
* for every pair of pieces a direction of one-norm at least one along which the first does not
  reach past the second by more than `tol`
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
theorem VPolytope.checkSeparated_sound {tol : ℚ} {R Q : List (List (Fin n → ℚ))}
    {L : List (List (List ℚ))} (h : VPolytope.checkSeparated tol R Q L = true)
    (r : Fin R.length) (q : Fin Q.length) : -- --- CONCL ---
    ∃ l : Fin n → ℝ, 1 ≤ ∑ i, |l i| ∧ ∀ x ∈ (Real.VPolytope.ofRows R[r]).toSet,
      ∀ y ∈ (Real.VPolytope.ofRows Q[q]).toSet,
        ∑ i, l i * x i ≤ ∑ i, l i * y i + tol := by -- --- PROOF ---
  simp only [VPolytope.checkSeparated, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h r q
  set l : Fin n → ℚ := fun i => ((L.getD r []).getD q []).getD i 0 with hl
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  rw [Rat.cast_one, Rat.cast_sum] at h1'
  simp only [Rat.cast_abs] at h1'
  refine ⟨fun i => (l i : ℝ), h1', fun x hx y hy => ?_⟩
  obtain ⟨α, hα, hα1, ex⟩ := VPolytope.mem_rows hx
  obtain ⟨γ, hγ, hγ1, ey⟩ := VPolytope.mem_rows hy
  -- along `l`, a point is the weighted mean of the values at the vertices
  have key : ∀ (V : List (Fin n → ℚ)) (β : Fin V.length → ℝ) (z : Vec ℝ n),
      (∀ i, z i = ∑ j, β j * V[j] i) →
      ∑ i, (l i : ℝ) * z i = ∑ j, β j * ((l ⬝ᵥ V[j] : ℚ) : ℝ) := by
    intro V β z e
    simp only [e, dotProduct, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- the checked inequality of every pair of vertices
  have hab : ∀ (a : Fin R[r].length) (b : Fin Q[q].length),
      ((l ⬝ᵥ R[r][a] : ℚ) : ℝ) ≤ ((l ⬝ᵥ Q[q][b] : ℚ) : ℝ) + tol := fun a b => by
    exact_mod_cast h2 a b
  rw [key _ α x ex, key _ γ y ey]
  have hb : ∀ a : Fin R[r].length,
      ((l ⬝ᵥ R[r][a] : ℚ) : ℝ) ≤ ∑ b, γ b * ((l ⬝ᵥ Q[q][b] : ℚ) : ℝ) + tol := by
    intro a
    calc ((l ⬝ᵥ R[r][a] : ℚ) : ℝ) = ∑ b, γ b * ((l ⬝ᵥ R[r][a] : ℚ) : ℝ) := by
          rw [← Finset.sum_mul, hγ1, one_mul]
      _ ≤ ∑ b, γ b * (((l ⬝ᵥ Q[q][b] : ℚ) : ℝ) + tol) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hab a b) (hγ b)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ1, one_mul]
  calc _ ≤ ∑ a, α a * (∑ b, γ b * ((l ⬝ᵥ Q[q][b] : ℚ) : ℝ) + tol) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (hα a)
    _ = _ := by rw [← Finset.sum_mul, hα1, one_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

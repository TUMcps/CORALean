module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckSum
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckWeightsSound
public import Mathlib.Analysis.Convex.Combination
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
# A sum that passes the check lies in the third union

## Inputs
* `tol` – tolerance per coordinate
* `R`, `S`, `P` – the unions
* `wit` – the witness

## Hypotheses
* `h` – the check passes

## Conclusion
* every point of `R` plus every point of `S` is within `tol` of a point of `P`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

set_option maxHeartbeats 400000 in -- casts of nested list sums
theorem VPolytope.checkSum_sound {tol : ℚ} {R S P : List (List (Fin n → ℚ))}
    {wit : List (List (ℕ × List (List (List ℚ))))}
    (h : VPolytope.checkSum tol R S P wit = true) {x y : Vec ℝ n}
    (hx : x ∈ Real.VPolytope.rowsUnion R) (hy : y ∈ Real.VPolytope.rowsUnion S) : -- --- CONCL ---
    ∃ z ∈ Real.VPolytope.rowsUnion P, ∀ i, |z i - (x i + y i)| ≤ tol := by -- --- PROOF ---
  simp only [VPolytope.checkSum, decide_eq_true_eq] at h
  obtain ⟨r, hr⟩ := hx
  obtain ⟨s, hs⟩ := hy
  obtain ⟨α, hα, hα1, ex⟩ := VPolytope.mem_rows hr
  obtain ⟨γ, hγ, hγ1, ey⟩ := VPolytope.mem_rows hs
  -- the piece of `P` named for this pair of pieces
  set k := ((wit.getD r []).getD s (0, [])).1
  have hab := fun (a : Fin R[r].length) (b : Fin S[s].length) =>
    VPolytope.checkWeights_sound (h r s a b)
  choose z hz hzt using hab
  -- the product of the weights of the two points
  set w : Fin R[r].length × Fin S[s].length → ℝ := fun p => α p.1 * γ p.2 with hw
  have hw0 : ∀ p ∈ Finset.univ, 0 ≤ w p := fun p _ => mul_nonneg (hα _) (hγ _)
  have hw1 : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hw, ← Finset.mul_sum, hγ1, mul_one, hα1]
  have hmem : ∑ p, w p • z p.1 p.2 ∈ (Real.VPolytope.ofRows (P.getD k [])).toSet :=
    (VPolytope.rows_convex _).sum_mem hw0 hw1 fun p _ => hz p.1 p.2
  -- an index past the end names no vertex, hence no point
  have hk : k < P.length := by
    by_contra hk
    rw [List.getD_eq_default _ _ (not_lt.mp hk)] at hmem
    obtain ⟨β, _, hβ1, _⟩ := VPolytope.mem_rows hmem
    simp at hβ1
  refine ⟨∑ p, w p • z p.1 p.2, ⟨⟨k, hk⟩, ?_⟩, fun i => ?_⟩
  · rwa [List.getD_eq_getElem _ _ hk] at hmem
  -- the sum, written over the pairs of vertices
  have e : x i + y i = ∑ p, w p * (R[r][p.1] i + S[s][p.2] i : ℝ) := by
    rw [ex i, ey i]
    simp only [Fintype.sum_prod_type, hw, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      calc α a * (R[r][a] i : ℝ) = (∑ b, γ b) * (α a * (R[r][a] i : ℝ)) := by
            rw [hγ1, one_mul]
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc γ b * (S[s][b] i : ℝ) = (∑ a, α a) * (γ b * (S[s][b] i : ℝ)) := by
            rw [hα1, one_mul]
        _ = _ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => by ring
  -- the error is a mean of the errors at the vertices
  have ez : (∑ p, w p • z p.1 p.2) i = ∑ p, w p * z p.1 p.2 i := by
    rw [Finset.sum_apply]
    rfl
  rw [ez, e, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p, |w p * z p.1 p.2 i - w p * (R[r][p.1] i + S[s][p.2] i : ℝ)|
      ≤ ∑ p, w p * (tol : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 p hp)]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
        have := hzt p.1 p.2 i
        simpa using this
    _ = tol := by rw [← Finset.sum_mul, hw1, one_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

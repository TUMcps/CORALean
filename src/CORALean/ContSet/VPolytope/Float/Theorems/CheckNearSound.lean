module

public import CORALean.ContSet.VPolytope.Float.Operations.CheckNear
public import CORALean.ContSet.VPolytope.Float.Theorems.CheckWeightsSound
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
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
# Points of a union that passes the check are near the other union

## Inputs
* `d` – distance
* `P`, `Q` – the unions
* `wit` – the witness

## Hypotheses
* `h` – the check passes

## Conclusion
* every point of `P` is within the Euclidean distance `d` of a point of `Q`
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
theorem VPolytope.checkNear_sound {d : ℚ} {P Q : List (List (Fin n → ℚ))}
    {wit : List (ℕ × List (List ℚ))} (h : VPolytope.checkNear d P Q wit = true) {x : Vec ℝ n}
    (hx : x ∈ Real.VPolytope.rowsUnion P) : -- --- CONCL ---
    ∃ y ∈ Real.VPolytope.rowsUnion Q, ∑ i, (y i - x i) ^ 2 ≤ (d : ℝ) ^ 2 := by -- --- PROOF ---
  simp only [VPolytope.checkNear, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, h⟩ := h
  obtain ⟨r, hr⟩ := hx
  obtain ⟨α, hα, hα1, ex⟩ := VPolytope.mem_rows hr
  set k := (wit.getD r (0, [])).1
  -- each vertex has a near point of the named piece
  have hv : ∀ a : Fin P[r].length, ∃ y ∈ (Real.VPolytope.ofRows (Q.getD k [])).toSet,
      ∑ i, (y i - P[r][a] i) ^ 2 ≤ (d : ℝ) ^ 2 := by
    intro a
    -- the weights of this vertex
    obtain ⟨h0, hs, hn⟩ := h r a
    set V := Q.getD k []
    set β := (wit.getD r (0, [])).2.getD a []
    set m := VPolytope.weightSum V β with hm
    have hc : VPolytope.checkWeights (∑ i, |VPolytope.weightedVertices V β i / m - P[r][a] i|) V
        (fun i => VPolytope.weightedVertices V β i / m) β = true := by
      simp only [VPolytope.checkWeights, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨h0, hs⟩, fun i => ?_⟩
      rw [← hm, mul_div_cancel₀ _ hs.ne', sub_self, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hs.le
    obtain ⟨_, _, _⟩ := VPolytope.checkWeights_sound hc
    -- they are nonnegative, so their normalization is in the piece
    have hg : ∀ j : ℕ, 0 ≤ β.getD j 0 := fun j => by
      rw [List.getD_eq_getElem?_getD]
      rcases hj : β[j]? with _ | b
      · simp
      · simpa using h0 b (List.mem_of_getElem? hj)
    have hs' : (0 : ℝ) < m := by exact_mod_cast hs
    refine ⟨fun i => ((VPolytope.weightedVertices V β i / m : ℚ) : ℝ),
      ⟨fun j => ((β.getD j 0 : ℚ) : ℝ) / m,
        fun j => div_nonneg (by exact_mod_cast hg j) hs'.le, ?_, ?_⟩, ?_⟩
    · change ∑ j : Fin V.length, ((β.getD j 0 : ℚ) : ℝ) / m = 1
      rw [← Finset.sum_div, div_eq_one_iff_eq hs'.ne']
      simp [hm, VPolytope.weightSum]
    · funext i
      change _ = (∑ j : Fin V.length, _ • fun i => (V[j] i : ℝ)) i
      rw [Finset.sum_apply]
      push_cast [VPolytope.weightedVertices]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by
        change _ = ((β.getD j 0 : ℚ) : ℝ) / m * (V[j] i : ℝ)
        ring
    -- the distance is the checked one over the mass
    · have e : ∀ i, ((VPolytope.weightedVertices V β i / m : ℚ) : ℝ) - P[r][a] i =
          ((VPolytope.weightedVertices V β i - m * P[r][a] i : ℚ) : ℝ) / m := by
        intro i
        push_cast
        field_simp
      simp only [e, div_pow, ← Finset.sum_div]
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      have := (Rat.cast_le (K := ℝ)).mpr hn
      rw [Rat.cast_sum, Rat.cast_pow, Rat.cast_mul] at this
      simp only [Rat.cast_pow] at this
      exact this
  choose y hy hyd using hv
  have hmem : ∑ a, α a • y a ∈ (Real.VPolytope.ofRows (Q.getD k [])).toSet :=
    (VPolytope.rows_convex _).sum_mem (fun a _ => hα a) hα1 fun a _ => hy a
  -- an index past the end names no vertex, hence no point
  have hk : k < Q.length := by
    by_contra hk
    rw [List.getD_eq_default _ _ (not_lt.mp hk)] at hmem
    obtain ⟨β, _, hβ1, _⟩ := VPolytope.mem_rows hmem
    simp at hβ1
  refine ⟨∑ a, α a • y a, ⟨⟨k, hk⟩, by rwa [List.getD_eq_getElem _ _ hk] at hmem⟩, ?_⟩
  -- coordinate by coordinate, the error is a mean of the errors
  have e : ∀ i, (∑ a, α a • y a) i - x i = ∑ a, α a * (y a i - P[r][a] i) := by
    intro i
    rw [Finset.sum_apply, ex i, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      change α a * y a i - _ = _
      ring
  -- the square of a weighted mean is at most the weighted mean of the squares
  have j : ∀ i, (∑ a, α a * (y a i - P[r][a] i)) ^ 2 ≤ ∑ a, α a * (y a i - P[r][a] i) ^ 2 := by
    intro i
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le (t := Finset.univ)
      (w := α) (p := fun a => y a i - P[r][a] i) (fun a _ => hα a) hα1 (fun _ _ => Set.mem_univ _)
    simpa [smul_eq_mul] using this
  calc ∑ i, ((∑ a, α a • y a) i - x i) ^ 2
      ≤ ∑ i, ∑ a, α a * (y a i - P[r][a] i) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [e i]
        exact j i
    _ = ∑ a, α a * ∑ i, (y a i - P[r][a] i) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ a, α a * (d : ℝ) ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hyd a) (hα a)
    _ = (d : ℝ) ^ 2 := by rw [← Finset.sum_mul, hα1, one_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

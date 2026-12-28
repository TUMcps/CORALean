module

public import CORALean.ContSet.Interval.Float.Operations.GridPoints
public import CORALean.Global.Float.Instances.Real.Instances
public import Mathlib.Data.List.Forall2

@[expose] public section

/-!
# The points of `gridPoints` lie in the box

At `ℝ`, every point of `Interval.gridPoints` has its entries between the bounds of its
dimension.

## Inputs
* `dims` – per dimension the bounds and the number of values
* `x` – point

## Hypotheses
* `hx` – the point belongs to the grid

## Conclusion
* entry by entry between the bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A counted number is the number. -/
private theorem Interval.aux_count (k : ℕ) : -- --- CONCL ---
    (Interval.step_countGrid k : ℝ) = k := by -- --- PROOF ---
  induction k with
  | zero => exact Nat.cast_zero.symm
  | succ k ih =>
    unfold Interval.step_countGrid at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    exact (Nat.cast_succ k).symm

/-- The values of one dimension lie between its bounds. -/
private theorem Interval.aux_values {lo hi v : ℝ} {s : ℕ} (ordered : lo ≤ hi)
    (hv : v ∈ Interval.step_valuesGrid lo hi s) : -- --- CONCL ---
    lo ≤ v ∧ v ≤ hi := by -- --- PROOF ---
  unfold Interval.step_valuesGrid at hv
  split_ifs at hv with one
  -- the midpoint
  · have mid : v = (lo + hi) / 2 := by
      rw [List.mem_singleton] at hv
      rw [hv, Interval.aux_count]
      rfl
    constructor <;> linarith
  -- the step number k of s - 1
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    have range : k ≤ s - 1 := Nat.le_sub_one_of_lt (List.mem_range.1 hk)
    have value : addUp lo (divUp (mulUp (addUp hi (neg lo)) (Interval.step_countGrid k))
        (Interval.step_countGrid (s - 1))) = lo + (hi - lo) * k / (s - 1 : ℕ) := by
      rw [Interval.aux_count, Interval.aux_count, sub_eq_add_neg]
      rfl
    rw [value]
    -- the fraction lies in the unit interval
    have low : (0 : ℝ) ≤ (hi - lo) * k / (s - 1 : ℕ) := by
      have := sub_nonneg.2 ordered
      positivity
    have high : (hi - lo) * k / (s - 1 : ℕ) ≤ hi - lo := by
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sub_nonneg.2 ordered) ?_
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 range) (sub_nonneg.2 ordered)
    constructor <;> linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem Interval.gridPoints_mem (dims : List (ℝ × ℝ × ℕ)) {x : List ℝ}
    (hx : x ∈ Interval.gridPoints dims) : -- --- CONCL ---
    List.Forall₂ (fun d v => d.1 ≤ v ∧ v ≤ d.2.1) dims x := by -- --- PROOF ---
  unfold Interval.gridPoints at hx
  split_ifs at hx with box
  swap
  · exact absurd hx List.not_mem_nil
  -- every dimension is ordered
  have ordered : ∀ d ∈ dims, d.1 ≤ d.2.1 := fun d hd =>
    of_decide_eq_true (List.all_eq_true.1 box d hd)
  clear box
  induction dims generalizing x with
  | nil =>
    rw [List.foldr_nil, List.mem_singleton] at hx
    rw [hx]
    exact List.Forall₂.nil
  | cons d rest ih =>
    rw [List.foldr_cons, List.mem_flatMap] at hx
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact List.Forall₂.cons (Interval.aux_values (ordered d List.mem_cons_self) hv)
      (ih hy fun e he => ordered e (List.mem_cons_of_mem d he))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

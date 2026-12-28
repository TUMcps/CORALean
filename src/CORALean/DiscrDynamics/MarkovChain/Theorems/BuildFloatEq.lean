module

public import CORALean.DiscrDynamics.MarkovChain.Operations.BuildFloat
public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.DiscrDynamics.GridPartition.Theorems.IntersectingCellsEqFloat

@[expose] public section

/-!
# The generic column of `build` is the share of the points

At `ℝ`, with CORA's cell tolerance, `MarkovChain.sharesFloat` is the column
`MarkovChain.transitionProbability` of the exact layer.

## Inputs
* `field` – partition with real dividers
* `pts` – points
* `s` – state

## Hypotheses
* none

## Conclusion
* the value stored for `s` is the share of the points whose first cell is `s`, `0` if none is
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The count of points, added up. -/
private theorem MarkovChain.aux_natSum (k : ℕ) : -- --- CONCL ---
    (List.range k).foldl (fun a (_ : ℕ) => addUp a one) (zero : ℝ) = k := by -- --- PROOF ---
  induction k with
  | zero => exact Nat.cast_zero.symm
  | succ k ih =>
    rw [List.range_succ, List.foldl_concat, ih, Nat.cast_succ]
    rfl


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.sharesFloat_eq (field : Float.GridPartition ℝ n) (pts : List (Vec ℝ n))
    (s : Fin (Float.GridPartition.nrOfCells field + 1)) : -- --- CONCL ---
    ((MarkovChain.sharesFloat field GridPartition.tol pts).map fun e =>
        if e.1 = s then e.2 else 0).sum
      = MarkovChain.transitionProbability field.nominal pts s := by -- --- PROOF ---
  -- the share of the points of one state
  set count : ℕ → ℕ := fun k => ((pts.map fun x =>
    (Float.GridPartition.intersectingCells field GridPartition.tol x x).headD 0).filter
      (· = k)).length with hcount
  -- over a list of distinct states: the state is there once or not at all
  have gen : ∀ l : List (Fin (Float.GridPartition.nrOfCells field + 1)), l.Nodup →
      ((l.filterMap fun t => if count t.val = 0 then none
          else some (t, (count t.val : ℝ) / pts.length)).map fun e =>
            if e.1 = s then e.2 else 0).sum
        = if s ∈ l then (count s.val : ℝ) / pts.length else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro h
      obtain ⟨ht, hl⟩ := List.nodup_cons.1 h
      by_cases hz : count t.val = 0
      · rw [List.filterMap_cons_none (by simp only [if_pos hz]), ih hl]
        by_cases hst : s = t
        · subst hst; simp [ht, hz]
        · simp [hst]
      -- and a state that has one is stored with its share
      · rw [List.filterMap_cons_some (b := (t, (count t.val : ℝ) / pts.length))
          (by simp only [if_neg hz]), List.map_cons, List.sum_cons, ih hl]
        by_cases hst : s = t
        · subst hst; simp [ht]
        · simp [hst, Ne.symm hst]
  -- the stored shares are these
  have stored : MarkovChain.sharesFloat field GridPartition.tol pts
      = (List.finRange (Float.GridPartition.nrOfCells field + 1)).filterMap fun t =>
        if count t.val = 0 then none else some (t, (count t.val : ℝ) / pts.length) := by
    refine List.filterMap_congr fun t _ => ?_
    simp only [hcount, MarkovChain.aux_natSum]
    rfl
  rw [stored, gen _ (List.nodup_finRange _), if_pos (List.mem_finRange s)]
  -- the states are the first cells of the exact layer
  have cells : count s.val = (pts.filter fun x =>
      (field.nominal.intersectingCells ⟨x, x⟩).headD 0 = s.val).length := by
    simp only [hcount, GridPartition.intersectingCells_real, List.filter_map, List.length_map]
    rfl
  rw [cells]
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.Global.Float.Instances.Real.Instances

@[expose] public section

/-!
# The stored column of a vector is the vector

At `ℝ` the pairs of `MarkovChain.nonzerosFloat` add up, row by row, to the vector they were taken
from: nothing is lost by leaving out the zeros.

## Inputs
* `x` – vector
* `i` – row

## Hypotheses
* none

## Conclusion
* the values stored for the row `i` sum to `x i`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {N : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.nonzerosFloat_dense (x : Fin N → ℝ) (i : Fin N) : -- --- CONCL ---
    ((MarkovChain.nonzerosFloat x).map fun e => if e.1 = i then e.2 else 0).sum
      = x i := by -- --- PROOF ---
  -- over a list of distinct rows: the row is there once or not at all
  have gen : ∀ l : List (Fin N), l.Nodup →
      ((l.filterMap fun k => if (le (x k) zero && le zero (x k)) = true then none
          else some (k, x k)).map fun e => if e.1 = i then e.2 else 0).sum
        = if i ∈ l then x i else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.1 h
      have rest := ih hl
      -- a row is left out only where its value is zero
      have zero_of : (le (x k) zero && le zero (x k)) = true → x k = 0 := by
        change (decide (x k ≤ 0) && decide (0 ≤ x k)) = true → _
        simpa using fun h₁ h₂ => le_antisymm h₁ h₂
      by_cases hz : (le (x k) zero && le zero (x k)) = true
      · rw [List.filterMap_cons_none (by simp only [if_pos hz]), rest]
        by_cases hik : i = k
        · subst hik; simp [hk, zero_of hz]
        · simp [hik]
      · rw [List.filterMap_cons_some (b := (k, x k)) (by simp only [if_neg hz]), List.map_cons,
          List.sum_cons, rest]
        by_cases hik : i = k
        · subst hik; simp [hk]
        · simp [hik, Ne.symm hik]
  simpa [MarkovChain.nonzerosFloat] using gen (List.finRange N) (List.nodup_finRange N)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

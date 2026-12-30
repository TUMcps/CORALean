module

public import CORALean.HybridDynamics.Parallel.Operations.StateBinds

@[expose] public section

/-!
# The blocks partition the joint state

The blocks, put one after the other, are the states `0, …, ∑ dims - 1` in order, each block as long
as its component: every joint state belongs to exactly one component, to one place in it.

## Inputs
* `dims` – number of states of each component

## Hypotheses
* none

## Conclusion
* the blocks concatenate to `0, …, ∑ dims - 1` and have the lengths `dims`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

/-- The blocks partition the joint state, in order, each of its component's size. -/
theorem ParallelHybridAutomaton.stateBinds_partition (dims : List ℕ) :
    (ParallelHybridAutomaton.stateBinds dims).flatten = List.range dims.sum ∧
      (ParallelHybridAutomaton.stateBinds dims).map List.length = dims :=
  ⟨List.flatten_splitLengths _ _ (by simp), List.map_splitLengths_length _ _ (by simp)⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

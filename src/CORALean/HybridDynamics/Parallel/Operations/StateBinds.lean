module

public import Mathlib.Data.List.SplitLengths

@[expose] public section

/-!
# The states of the components in the joint state

The constructor of `parallelHybridAutomaton.m` gives each component a consecutive block of the
joint state, one block after the other (CORA's `bindsStates`), counted from `0`.

## Inputs
* `dims` – number of states of each component

## Output
* the states of each component
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `bindsStates`: the blocks of the joint state, from state `0`. -/
def ParallelHybridAutomaton.stateBinds (dims : List ℕ) : List (List ℕ) :=
  dims.splitLengths (List.range dims.sum)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

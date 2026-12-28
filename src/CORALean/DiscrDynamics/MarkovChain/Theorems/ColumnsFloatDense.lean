module

public import CORALean.DiscrDynamics.MarkovChain.Operations.Basic
public import CORALean.DiscrDynamics.MarkovChain.Theorems.NonzerosFloatDense

@[expose] public section

/-!
# The constructor stores the matrix

At `ℝ` the sparse columns of `MarkovChain.columnsFloat` give every entry of the transition matrix
back.

## Inputs
* `M` – transition matrix
* `i` – row
* `j` – column

## Hypotheses
* none

## Conclusion
* the values that column `j` stores for row `i` sum to `M i j`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {N : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MarkovChain.columnsFloat_dense (M : Fin N → Fin N → ℝ) (i j : Fin N) :
    ((MarkovChain.columnsFloat M j).map fun e => if e.1 = i then e.2 else 0).sum
      = M i j := by
  -- the column is the nonzero entries of that column
  exact MarkovChain.nonzerosFloat_dense (fun i => M i j) i

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

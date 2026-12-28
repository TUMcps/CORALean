module

public import CORALean.Global.Float.FloatOps
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The nonzero entries of a column, generic in the scalar

`aux_nonzeros` of CORA.cpp's Markov chain: the entries of a column that are not `0`, with their
rows ascending. The stored form of a transition matrix is these columns (`nonzerosFloat_dense`).

## Inputs
* `x` – column of numbers

## Output
* the pairs of row and value
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.nonzerosFloat (x : Fin N → 𝕋) : List (Fin N × 𝕋) :=
  -- compared as C++ compares doubles with zero
  let isZero : Fin N → Bool := fun i =>
    le (x i) zero && le zero (x i)
  -- the other rows with their values
  (List.finRange N).filterMap fun i =>
    if isZero i then none
    else some (i, x i)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

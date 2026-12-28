module

public import CORALean.Global.Float.FloatOps
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `priv_project`: the probabilities of the segments of one dimension

The probability of every state, summed over its inputs from the last on, and these added up per
segment in the order of the cells; the state `0` is the outside and belongs to no segment.

## Inputs
* `seg` – segment of every cell along the dimension
* `p` – probabilities of the states and their inputs
* `k` – segment

## Output
* probability of the segment `k`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N m S : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.marginalFloat (seg : Fin N → Fin S) (p : Fin (N + 1) → Fin m → 𝕋)
    (k : Fin S) : 𝕋 :=
  (List.finRange N).foldl (fun total c =>
    if seg c = k then
      addUp total ((List.finRange m).foldr (fun u acc => addUp (p c.succ u) acc) zero)
    else total) zero

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

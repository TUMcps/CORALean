module

public import CORALean.Global.Float.FloatOps
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# `priv_gammaMatrix`: the weights of the change of the inputs

The matrix that moves probability between the inputs of a state: `W i j = 1 / ((i - j)^2 + g)`,
every column divided by its sum, in CORA.cpp's order (the sum from the last entry on).

## Inputs
* `m` – number of inputs
* `g` – gamma
* `i` – row
* `j` – column

## Output
* `W`, entry by entry
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def MarkovChain.inputChangeFloat (m : ℕ) (g : 𝕋) (i j : Fin m) : 𝕋 :=
  let count := fun k : ℕ => (List.range k).foldl (fun a _ => addUp a one) (zero : 𝕋)
  -- the weight of a change, the square of the index difference an exact integer
  let w := fun a b : Fin m => divUp one (addUp (count (((a : ℤ) - (b : ℤ)).natAbs ^ 2)) g)
  -- the column normalized
  divUp (w i j) ((List.finRange m).foldr (fun k acc => addUp (w k j) acc) zero)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

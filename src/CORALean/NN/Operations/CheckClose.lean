module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether numbers are near their originals, relative to them

`|w' i - w i| ≤ rel |w i| + abs`, decided over ℚ: what a cast to a coarser format must satisfy.

## Inputs
* `rel` – relative tolerance
* `abs` – absolute tolerance
* `w` – the originals
* `w'` – the claimed values

## Output
* whether every value is near its original
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.checkClose (rel abs : ℚ) (w w' : Fin n → ℚ) : Bool :=
  (∀ i, |w' i - w i| ≤ rel * |w i| + abs : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

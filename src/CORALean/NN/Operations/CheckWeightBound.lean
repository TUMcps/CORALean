module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether drawn weights lie within `1 / √k`

`w i² k ≤ (1 + tol)²`, decided over ℚ: the bound of Glorot's uniform weights for `k` inputs.

## Inputs
* `tol` – relative tolerance
* `k` – number of inputs of the layer
* `w` – the weights

## Output
* whether every weight is within the bound
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def NeuralNetwork.checkWeightBound (tol : ℚ) (k : ℕ) (w : Fin n → ℚ) : Bool :=
  -- a negative tolerance or a layer without inputs has no bound
  if tol < 0 then
    false
  else if k = 0 then
    false
  else
    let top := (1 + tol) ^ 2
    (∀ i, w i ^ 2 * k ≤ top : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

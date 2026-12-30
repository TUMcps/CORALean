module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Raising the orders of chosen neurons

The update of `@neuralNetwork/refine.m`: every chosen neuron moves up one order, never past the
largest order; the others keep theirs. Which neurons are chosen is the refinement heuristic's.

## Inputs
* `maxOrder` – the largest order
* `pick` – whether neuron `j` of layer `k` is chosen
* `orders` – the order of every neuron, per layer

## Output
* the new orders
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every chosen neuron one order up, at most `maxOrder`. -/
def raiseOrders (maxOrder : ℕ) (pick : ℕ → ℕ → Bool) (orders : List (List ℕ)) :
    List (List ℕ) :=
  orders.mapIdx fun k o => o.mapIdx fun j v => if pick k j then min (v + 1) maxOrder else v

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

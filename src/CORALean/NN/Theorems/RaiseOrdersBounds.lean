module

public import CORALean.NN.Operations.RaiseOrders
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# What a refinement step may change

No layer or neuron is added or lost, and from orders within the largest one every new order is the
old one or one more, still within the largest one, whatever neurons are chosen.

## Inputs
* `maxOrder` – the largest order
* `pick` – the chosen neurons
* `orders` – the orders
* `k` – a layer
* `j` – a neuron

## Hypotheses
* `h` – the old order is at most the largest

## Conclusion
* the shape is kept, and the new order is between the old one and one more, within the largest
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =======================================  MAIN THEOREM  ======================================= --

/-- The shape is kept and every order goes up by at most one, never past `maxOrder`. -/
theorem raiseOrders_bounds (maxOrder : ℕ) (pick : ℕ → ℕ → Bool) (orders : List (List ℕ))
    (k j : ℕ) (h : (orders.getD k []).getD j 0 ≤ maxOrder) : -- --- CONCL ---
    let new := raiseOrders maxOrder pick orders
    new.length = orders.length ∧ (new.getD k []).length = (orders.getD k []).length ∧
      (orders.getD k []).getD j 0 ≤ (new.getD k []).getD j 0 ∧
      (new.getD k []).getD j 0 ≤ (orders.getD k []).getD j 0 + 1 ∧
      (new.getD k []).getD j 0 ≤ maxOrder := by -- --- PROOF ---
  intro new
  -- layer `k` of the result is layer `k` of the orders with its chosen neurons raised
  have hk : new.getD k [] =
      (orders.getD k []).mapIdx fun j v => if pick k j then min (v + 1) maxOrder else v := by
    simp only [new, raiseOrders, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
    cases orders[k]? <;> simp
  refine ⟨by simp [new, raiseOrders], by rw [hk, List.length_mapIdx], ?_⟩
  -- neuron `j`: outside the layer the order is `0` before and after
  have hj : (new.getD k []).getD j 0 = if j < (orders.getD k []).length then
      (if pick k j then min ((orders.getD k []).getD j 0 + 1) maxOrder
        else (orders.getD k []).getD j 0) else (orders.getD k []).getD j 0 := by
    rw [hk]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
    by_cases hl : j < ((orders[k]?).getD []).length
    · simp [hl]
    · simp [Nat.le_of_not_lt hl]
      exact fun c _ => absurd c hl
  rw [hj]
  split_ifs <;> omega

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

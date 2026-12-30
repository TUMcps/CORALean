module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a zonotope holds points, by their factors, up to a tolerance

For every point the witness is a factor vector in the unit box whose point of the zonotope is
near it. The zonotope then holds the hull of the points.

## Inputs
* `tol` – tolerance per coordinate
* `c` – center
* `G` – generators
* `points` – the points
* `B` – per point, its factors

## Output
* whether every point is held
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.checkHoldsPoints (tol : ℚ) (c : Fin n → ℚ) (G points : List (Fin n → ℚ))
    (B : List (List ℚ)) : Bool :=
  (∀ p : Fin points.length,
    (∀ j : Fin G.length, |(B.getD p []).getD j 0| ≤ 1) ∧
      ∀ i, |c i + ∑ j : Fin G.length, (B.getD p []).getD j 0 * G[j] i - points[p] i| ≤ tol : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

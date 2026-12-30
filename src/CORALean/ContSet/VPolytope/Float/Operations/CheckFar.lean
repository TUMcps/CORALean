module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Whether a point has at least a distance from a union of polytopes

For every piece the witness is a direction `l` of Euclidean length at most one along which the
point lies at least `d` beyond every vertex of the piece.

## Inputs
* `d` – distance
* `v` – the point
* `Q` – the union
* `L` – per piece, the direction

## Output
* whether the point is far
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def VPolytope.checkFar (d : ℚ) (v : Fin n → ℚ) (Q : List (List (Fin n → ℚ)))
    (L : List (List ℚ)) : Bool :=
  (∀ q : Fin Q.length,
    ∑ i : Fin n, ((L.getD q []).getD i 0) ^ 2 ≤ 1 ∧
      ∀ b : Fin Q[q].length,
        d ≤ (fun i : Fin n => (L.getD q []).getD i 0) ⬝ᵥ (v - Q[q][b]) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

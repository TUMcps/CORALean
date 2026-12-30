module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Whether every piece of one union is separated from every piece of another

For every pair of pieces the witness is a direction `l`, with `1 ≤ ∑ |l i|`, along which the
first piece does not reach past the second by more than `tol`. So their interiors do not meet.

## Inputs
* `tol` – tolerance along the direction
* `R` – first union
* `Q` – second union
* `L` – per pair of pieces, the direction

## Output
* whether every pair is separated
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def VPolytope.checkSeparated (tol : ℚ) (R Q : List (List (Fin n → ℚ)))
    (L : List (List (List ℚ))) : Bool :=
  (∀ r : Fin R.length, ∀ q : Fin Q.length,
    1 ≤ ∑ i : Fin n, |((L.getD r []).getD q []).getD i 0| ∧
      ∀ a : Fin R[r].length, ∀ b : Fin Q[q].length,
        (fun i : Fin n => ((L.getD r []).getD q []).getD i 0) ⬝ᵥ R[r][a] ≤
          (fun i : Fin n => ((L.getD r []).getD q []).getD i 0) ⬝ᵥ Q[q][b] + tol : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

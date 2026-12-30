module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Whether an ellipsoid lies in halfspaces, up to a tolerance

For a row `a ⬝ x ≤ β` the support `a ⬝ q + √(aᵀ Q a)` is at most `β + tol`, decided over ℚ by
the square of the root.

## Inputs
* `tol` – tolerance on a row
* `Q` – shape matrix
* `q` – center
* `R` – the rows `(a, β)`

## Output
* whether the ellipsoid lies in every halfspace
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.checkInsideRows (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (R : List ((Fin n → ℚ) × ℚ)) : Bool :=
  (∀ r : Fin R.length,
    0 ≤ R[r].2 + tol - R[r].1 ⬝ᵥ q ∧
      R[r].1 ⬝ᵥ Q.mulVec R[r].1 ≤ (R[r].2 + tol - R[r].1 ⬝ᵥ q) ^ 2 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

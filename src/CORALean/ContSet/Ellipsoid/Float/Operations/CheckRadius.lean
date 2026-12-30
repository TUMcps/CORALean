module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a number is the radius of an ellipsoid, up to a tolerance

The answer of an eigenvalue routine, checked over ℚ: `r² (1 + tol) I - Q` is positive semi-definite,
and the witness `v` reaches `r² (1 - tol)`.

## Inputs
* `tol` – relative tolerance on `r²`
* `Q` – the shape matrix
* `r` – the claimed radius, the root of the largest eigenvalue of `Q`
* `v` – witness, an eigenvector of the largest eigenvalue

## Output
* whether both bounds hold
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.checkRadius (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (r : ℚ) (v : Fin n → ℚ) : Bool :=
  (0 ≤ r && 0 ≤ tol && tol < 1 : Bool) &&
    Ellipsoid.holdsOffset (fun i j => (if i = j then r ^ 2 * (1 + tol) else 0) - Q i j) 0 &&
    (v ≠ 0 && r ^ 2 * (1 - tol) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

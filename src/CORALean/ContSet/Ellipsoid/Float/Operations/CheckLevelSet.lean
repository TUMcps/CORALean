module

public import CORALean.ContSet.Ellipsoid.Float.Operations.InverseExact
public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a quadratic function is the form of an ellipsoid, `(x - q)ᵀ Q⁻¹ (x - q) - 1`

## Inputs
* `tol` – tolerance, relative to the size of the exact form
* `Q` – the shape matrix
* `q` – the center
* `F` – the claimed function `xᵀ P x - 2 xᵀ h + c` as the matrix `[[c, -hᵀ], [-h, P]]` in `(1, x)`

## Output
* whether `Q` is positive semi-definite and invertible and `F` near the exact form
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

def Ellipsoid.checkLevelSet (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) : Bool :=
  Ellipsoid.holdsOffset Q 0 &&
    match Ellipsoid.inverseExact Q with
    | none => false
    | some P => Ellipsoid.checkClose tol F
        (Ellipsoid.homogeneousForm (q ⬝ᵥ (P *ᵥ q) - 1) (P *ᵥ q) P)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

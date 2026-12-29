module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

/-!
# The shape matrix of an exact verdict

A shape matrix made symmetric, as rounding may have left it just off, and grown by the tolerance, at
most by CORA.cpp's default, a hundred units in the last place.

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix

## Output
* the grown symmetric part, `(1 + tol) (Q + Qᵀ) / 2`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.shapeQ (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (1 + min tol (100 / 2 ^ 52)) * (Q i j + Q j i) / 2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

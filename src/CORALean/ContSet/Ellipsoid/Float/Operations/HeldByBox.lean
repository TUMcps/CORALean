module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Whether a parallelotope is proved to hold an ellipsoid of the same center

The inverse of the generator matrix gives the factors of a point. The largest value of one of them
over the ellipsoid is the square root of the quadratic form of its row, compared over the rationals.

## Inputs
* `Q` – the shape matrix of the ellipsoid
* `G` – the generators of the parallelotope, one per column
* `W` – the inverse of `G`

## Output
* `true` if `W` is the inverse and no factor exceeds one, `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.heldByBox (Q G W : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  -- the inverse
  (∀ i k, ∑ j, G i j * W j k = if i = k then 1 else 0 : Bool) &&
    -- the squares of the largest factors
    (∀ j, ∑ i, ∑ k, W j i * Q i k * W j k ≤ 1 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

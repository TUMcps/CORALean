module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Whether an ellipsoid is proved to lie above a value along a direction

The least value of `aᵀ x` over the ellipsoid is `aᵀ q` less the root of the quadratic form of `a`,
compared by its square over the rationals.

## Inputs
* `Q` – the shape matrix of the ellipsoid
* `q` – its center
* `a` – the direction
* `lo` – the bound from below along `a`

## Output
* `true` if every point lies above `lo`, `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.liesAbove (Q : Matrix (Fin n) (Fin n) ℚ) (q a : Fin n → ℚ) (lo : ℚ) : Bool :=
  let reach := ∑ i, a i * q i - lo
  (0 ≤ reach : Bool) && (∑ i, ∑ k, a i * Q i k * a k ≤ reach ^ 2 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

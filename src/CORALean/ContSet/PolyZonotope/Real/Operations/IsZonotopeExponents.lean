module

public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Whether a polynomial zonotope is its zonotope, read off the exponent matrix

Every dependent generator is one factor to the power one, and no factor serves two generators
(CORA.cpp's `priv_is_its_zonotope`). Then the monomials are factors of their own, as the
coefficients of a zonotope are.

## Inputs
* `E` – exponent matrix, factors × dependent generators

## Output
* whether the exponents are distinct unit vectors
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

variable {p h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every column of `E` is a unit vector and no two columns are the same one. -/
def PolyZonotope.isZonotopeExponents (E : Fin p → Fin h → ℕ) : Bool :=
  -- every column: one entry 1, the others 0
  ((List.finRange h).all fun i => (List.finRange p).any fun k =>
    E k i == 1 && (List.finRange p).all fun k' => k' == k || E k' i == 0) &&
  -- every factor: in one column at most
  (List.finRange p).all fun k => (List.finRange h).all fun i => (List.finRange h).all fun i' =>
    E k i == 0 || E k i' == 0 || i == i'

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

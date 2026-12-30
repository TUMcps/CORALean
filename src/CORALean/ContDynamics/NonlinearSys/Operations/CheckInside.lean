module

public import CORALean.Global.Float.Interfaces
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat

@[expose] public section

/-!
# `checkInside`: a state inside a polytope by more than a tolerance

A simulated state `x` that is within `tol` of the exact one shows that the exact one lies in
`{z | C z ≤ d}` if every row holds at `x` with the margin `tol · Σ_j |C i j|`. With the set of the
unsafe states this is a counterexample.

## Inputs
* `tol` – tolerance
* `C` – rows of the polytope
* `d` – their offsets
* `x` – state

## Output
* whether every row holds with the margin
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether `C x ≤ d` with the margin that an error of `tol` in every coordinate of `x` needs. -/
def NonlinearSys.checkInside (tol : ℚ) (C : Fin k → Fin n → ℚ) (d : Fin k → ℚ) (x : Fin n → ℚ) :
    Bool :=
  (∀ i, (∑ j, C i j * x j) + tol * ∑ j, |C i j| ≤ d i : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

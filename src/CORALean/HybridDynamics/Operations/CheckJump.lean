module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

/-!
# `checkJump`: a simulated jump against the guard and the reset

A simulation of a hybrid automaton returns the state `x` at which it takes a transition and the
state `x'` after it, and proves nothing about them. The check accepts the jump if `x` satisfies the
guard `{z | C z ≤ d, Cₑ z = dₑ}` up to `tol` in every row, and `x'` is within `tol` of the linear
reset `A x + c` in every coordinate, decided exactly over ℚ. A hyperplane guard is one equality.

## Inputs
* `tol` – tolerance
* `C` – inequality rows of the guard
* `d` – their offsets
* `Ce` – equality rows of the guard
* `de` – their offsets
* `A` – matrix of the reset
* `c` – offset of the reset
* `x` – state before the jump
* `x'` – state after it

## Output
* whether the jump is accepted
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n m k l : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the jump from `x` to `x'` takes place on the guard and applies the reset, up to
`tol`. -/
def HybridAutomaton.checkJump (tol : ℚ) (C : Fin m → Fin n → ℚ) (d : Fin m → ℚ)
    (Ce : Fin k → Fin n → ℚ) (de : Fin k → ℚ) (A : Fin l → Fin n → ℚ) (c : Fin l → ℚ)
    (x : Fin n → ℚ) (x' : Fin l → ℚ) : Bool :=
  ((∀ i, (∑ j, C i j * x j) ≤ d i + tol) ∧ (∀ i, |(∑ j, Ce i j * x j) - de i| ≤ tol) ∧
    (∀ i, |x' i - ((∑ j, A i j * x j) + c i)| ≤ tol) : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

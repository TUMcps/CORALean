module

public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# The inverse of a rational matrix, checked

## Inputs
* `Q` – a square matrix

## Output
* `P` with `Q P = 1`, `none` if the elimination finds none
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.inverseExact (Q : Matrix (Fin n) (Fin n) ℚ) : Option (Matrix (Fin n) (Fin n) ℚ) :=
  let rows := Array.ofFn fun i => Array.ofFn fun j => Q i j
  let cols := Array.ofFn fun k : Fin n =>
    (LinProg.solveQ rows (Array.ofFn fun i : Fin n => if i = k then 1 else 0) n).getD #[]
  let P : Matrix (Fin n) (Fin n) ℚ := fun i k => (cols.getD k #[]).getD i 0
  if ∀ i j, (Q * P) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j then some P else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

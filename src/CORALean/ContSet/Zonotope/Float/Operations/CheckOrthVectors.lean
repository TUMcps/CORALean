module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether vectors are orthonormal and orthogonal to the generators of a zonotope

## Inputs
* `h` – number of generators
* `k` – number of vectors
* `tol` – tolerance
* `G` – the generators
* `V` – the claimed vectors

## Output
* whether there are `max (n - h) 0` of them, orthonormal and orthogonal to every generator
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

def Zonotope.checkOrthVectors {h k : ℕ} (tol : ℚ) (G : Fin h → Fin n → ℚ) (V : Fin k → Fin n → ℚ) :
    Bool :=
  (k = n - h &&
    (∀ i j, |V i ⬝ᵥ V j - if i = j then 1 else 0| ≤ tol) &&
    ∀ i l, |V i ⬝ᵥ G l| ≤ tol * (1 + ∑ x, |G l x|) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

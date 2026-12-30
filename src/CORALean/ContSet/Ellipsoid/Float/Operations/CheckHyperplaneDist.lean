module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a number is the signed distance of an ellipsoid to a hyperplane

The distance to `aᵀ x = β` is `(|β - aᵀ q| - √(aᵀ Q a)) / √(aᵀ a)`; the two roots are enclosed
by the witnesses, whose squares are compared exactly.

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix
* `q` – the center
* `a` – normal of the hyperplane
* `β` – offset of the hyperplane
* `d` – the claimed distance
* `αl` – witness below the root
* `αu` – witness above the root
* `σl` – witness below the second root
* `σu` – witness above the second root

## Output
* whether `Q` is positive semi-definite and `d` near the distance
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

def Ellipsoid.checkHyperplaneDist (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (q a : Fin n → ℚ)
    (β d αl αu σl σu : ℚ) : Bool :=
  let A := a ⬝ᵥ a
  let S := a ⬝ᵥ (Q *ᵥ a)
  let m := |β - a ⬝ᵥ q|
  let near (α σ : ℚ) : Bool := |d * α + σ - m| ≤ tol * (1 + m)
  Ellipsoid.holdsOffset Q 0 && (0 < A && 0 ≤ αl && αl ^ 2 ≤ A && 0 ≤ αu && A ≤ αu ^ 2 &&
    0 ≤ σl && σl ^ 2 ≤ S && 0 ≤ σu && S ≤ σu ^ 2 : Bool) &&
    near αl σl && near αl σu && near αu σl && near αu σu

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

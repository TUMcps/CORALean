module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a point is where a ray leaves a zonotope

The point is near the zonotope, by the witness factors `β`, and no point of the ray behind it lies
in the zonotope, by the witness direction `l`: the point is on the supporting hyperplane of `l`.

## Inputs
* `h` – number of generators
* `tol` – tolerance
* `c` – center of the zonotope
* `G` – its generators
* `x` – the claimed boundary point
* `dir` – direction of the ray
* `β` – factors of a point near `x`
* `l` – normal of a supporting hyperplane

## Output
* whether the two witnesses hold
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

def Zonotope.checkBoundaryPoint {h : ℕ} (tol : ℚ) (c : Fin n → ℚ) (G : Fin h → Fin n → ℚ)
    (x dir : Fin n → ℚ) (β : Fin h → ℚ) (l : Fin n → ℚ) : Bool :=
  (0 ≤ tol &&
    (∀ k, |β k| ≤ 1) &&
    (∀ i, |c i + ∑ k, β k * G k i - x i| ≤ tol) &&
    l ⬝ᵥ c + ∑ k, |l ⬝ᵥ G k| - l ⬝ᵥ x ≤ tol &&
    0 < l ⬝ᵥ dir : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

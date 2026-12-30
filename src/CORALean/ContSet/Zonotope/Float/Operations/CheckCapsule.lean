module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a capsule holds a zonotope

The distance to the segment `cc ± g` is convex, so it is enough that every vertex
`c ± G₁ ± … ± G_h` is within `r` of the segment.

## Inputs
* `tol` – tolerance on `r²`
* `c` – center of the zonotope
* `G` – its generators
* `cc` – center of the capsule
* `g` – half of its segment
* `r` – its radius

## Output
* whether every vertex is within `r`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The squared distance of `v` to the segment `cc ± g`. -/
@[step_of Zonotope.checkCapsule]
def Zonotope.step_segmentDist (cc g v : Fin n → ℚ) : ℚ :=
  let t := max (-1) (min 1 ((v - cc) ⬝ᵥ g / (g ⬝ᵥ g)))
  (v - cc - t • g) ⬝ᵥ (v - cc - t • g)

/-- Whether every corner of the remaining generators is within the bound. -/
@[step_of Zonotope.checkCapsule]
def Zonotope.step_vertices (cc g : Fin n → ℚ) (bound : ℚ) :
    (Fin n → ℚ) → List (Fin n → ℚ) → Bool
  | v, [] => (Zonotope.step_segmentDist cc g v ≤ bound : Bool)
  | v, a :: gs => Zonotope.step_vertices cc g bound (v + a) gs &&
      Zonotope.step_vertices cc g bound (v - a) gs


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.checkCapsule (tol : ℚ) (c : Fin n → ℚ) (G : List (Fin n → ℚ)) (cc g : Fin n → ℚ)
    (r : ℚ) : Bool :=
  (0 ≤ tol && 0 ≤ r : Bool) && Zonotope.step_vertices cc g (r ^ 2 * (1 + tol) + tol) c G

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

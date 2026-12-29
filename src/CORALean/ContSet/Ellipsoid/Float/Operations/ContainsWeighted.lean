module

public import CORALean.ContSet.Ellipsoid.Float.Operations.ShapeQ
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Whether an ellipsoid holds a zonotope, by weights, exactly

CORA.cpp's `Ellipsoid::contains` of a zonotope by the method `approx`, with a proof, at a tolerance
that is only rounding (`shapeQ`). For weights `w` with `wⱼ > 0` of sum at most one, `∑ gⱼ gⱼᵀ / wⱼ`
is the shape of an ellipsoid that holds every sum `∑ xⱼ gⱼ` with `|xⱼ| ≤ 1`. The weights are the
dual solution of the semidefinite program of CORA's Euclidean norm of a zonotope; any will do.

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix of the ellipsoid
* `gs` – the offset of the zonotope's center and its generators, each with its weight

## Output
* whether the weights prove it
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.containsWeighted (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ)
    (gs : List ((Fin n → ℚ) × ℚ)) : Bool :=
  let W := Ellipsoid.shapeQ tol Q
  (∀ i j, W i j = W j i : Bool) && (∀ k : Fin gs.length, 0 < gs[k].2 : Bool) &&
    (∑ k : Fin gs.length, gs[k].2 ≤ 1 : Bool) &&
    (negativeDirection fun i j =>
      W i j - ∑ k : Fin gs.length, gs[k].1 i * gs[k].1 j / gs[k].2).isNone

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

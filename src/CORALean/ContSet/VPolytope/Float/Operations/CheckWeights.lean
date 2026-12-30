module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import CORALean.ContSet.VPolytope.Float.Operations.Basic

@[expose] public section

/-!
# Whether weights place a point in the hull of vertices, up to a tolerance

The weights need not sum to one: they are divided by their sum, so floating-point weights can
be checked exactly over ℚ.

## Inputs
* `tol` – tolerance per coordinate
* `V` – the vertices
* `x` – the point
* `β` – one weight per vertex

## Output
* whether the weights are nonnegative with positive sum and the combination is near `x`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def VPolytope.checkWeights (tol : ℚ) (V : List (Fin n → ℚ)) (x : Fin n → ℚ) (β : List ℚ) : Bool :=
  ((∀ b ∈ β, 0 ≤ b) && 0 < VPolytope.weightSum V β &&
    ∀ i, |VPolytope.weightedVertices V β i - VPolytope.weightSum V β * x i| ≤
      tol * VPolytope.weightSum V β : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

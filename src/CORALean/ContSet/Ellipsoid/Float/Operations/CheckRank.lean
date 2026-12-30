module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a number is the numerical rank of a shape matrix

`r` is the rank of the symmetric `Q` above `t` if `vᵀ Q v > t |v|²` on an `r`-dimensional space and
`vᵀ Q v ≤ t |v|²` on an `(n - r)`-dimensional one, the witnesses being bases of the two.

## Inputs
* `r` – the claimed radius
* `s` – the claimed value
* `t` – the value up to which an eigenvalue counts as zero
* `Q` – the shape matrix
* `V` – witness, `r` directions above `t`
* `W` – witness, `s` directions at most `t`

## Output
* whether `r + s = n` and the two bounds hold
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.checkRank {r s : ℕ} (t : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ)
    (V : Matrix (Fin n) (Fin r) ℚ) (W : Matrix (Fin n) (Fin s) ℚ) : Bool :=
  let A := Q - Matrix.diagonal fun _ => t
  (r + s = n && ∀ i j, Q i j = Q j i : Bool) &&
    Ellipsoid.holdsOffset (V.transpose * A * V) 0 && ((V.transpose * A * V).det ≠ 0 : Bool) &&
    Ellipsoid.holdsOffset (-(W.transpose * A * W)) 0 && ((W.transpose * W).det ≠ 0 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

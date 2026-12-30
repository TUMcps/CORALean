module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a number is the volume of an ellipsoid, up to a tolerance

The volume is `V_n √(det Q)`, its square `c π^(2⌊n/2⌋) det Q` with a rational `c`; the determinant
is exact and `π` is enclosed by two decimals of twenty digits.

## Inputs
* `tol` – relative tolerance on the square of the volume
* `Q` – the shape matrix
* `v` – the claimed volume

## Output
* whether `Q` is positive semi-definite and `v²` is near the square of the volume
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rational factor of the square of the volume of the unit ball of `n` dimensions. -/
@[step_of Ellipsoid.checkVolume]
def Ellipsoid.step_ballSq (n : ℕ) : ℚ :=
  let m := n / 2
  if n % 2 = 0 then 1 / (m.factorial : ℚ) ^ 2
  else 4 ^ (2 * m + 1) * (m.factorial : ℚ) ^ 2 / ((2 * m + 1).factorial : ℚ) ^ 2


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.checkVolume (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (v : ℚ) : Bool :=
  let c := Ellipsoid.step_ballSq n * Q.det
  let k := 2 * (n / 2)
  Ellipsoid.holdsOffset Q 0 &&
    (0 ≤ v && 0 ≤ tol && tol < 1 &&
      (1 - tol) * (c * (314159265358979323847 / 10 ^ 20) ^ k) ≤ v ^ 2 &&
      v ^ 2 ≤ (1 + tol) * (c * (314159265358979323846 / 10 ^ 20) ^ k) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

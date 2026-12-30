module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Whether a number is the largest density of a confidence set

The density on the boundary of the `m`-sigma set is `exp(-m² / 2) / √((2π)ⁿ det Σ)`, so its square
times `(2π)ⁿ det Σ exp(m²)` is `1`; the exponential is enclosed by partial sums of its series at an
argument of at most `1`, raised to a whole power, and `π` by two decimals of twenty digits.

## Inputs
* `tol` – relative tolerance on the square of the density
* `m` – the confidence bound
* `S` – the covariance
* `v` – the claimed density

## Output
* whether the determinant is positive and `v²` is near the square of the density
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The first eighteen terms of the series of `exp y`. -/
@[step_of ProbZonotope.checkMax]
def ProbZonotope.step_expSum (y : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 18, y ^ k / (k.factorial : ℚ)


-- =====================================  MAIN DEFINITION  ====================================== --

def ProbZonotope.checkMax (tol m : ℚ) (S : Matrix (Fin n) (Fin n) ℚ) (v : ℚ) : Bool :=
  let det := (Matrix.of fun i j => (S i j + S j i) / 2).det
  let K := max 1 ⌈m ^ 2⌉.toNat
  let y := m ^ 2 / K
  let lo := ProbZonotope.step_expSum y ^ K
  let hi := (ProbZonotope.step_expSum y + y ^ 18 * 19 / ((Nat.factorial 18 : ℚ) * 18)) ^ K
  (0 < det && 0 ≤ v && 0 ≤ tol &&
    1 - tol ≤ v ^ 2 * (2 * (314159265358979323846 / 10 ^ 20)) ^ n * det * lo &&
    v ^ 2 * (2 * (314159265358979323847 / 10 ^ 20)) ^ n * det * hi ≤ 1 + tol : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

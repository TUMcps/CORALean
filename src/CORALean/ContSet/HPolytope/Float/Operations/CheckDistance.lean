module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Whether a number is the distance of a point to a halfspace polytope

A near point `x` of `{y | A y ≤ b}` bounds the distance from above, multipliers `λ ≥ 0` from below:
`u = Aᵀ λ` separates `p` from the polytope by `uᵀ p - λᵀ b`.

## Inputs
* `tol` – tolerance on the square of the distance
* `A` – halfspace normals
* `b` – their offsets
* `p` – the point
* `d` – the claimed distance
* `x` – witness, a nearest point
* `μ` – witness, the multipliers `λ`

## Output
* whether `d` is near the distance
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {m n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def HPolytope.checkDistance (tol : ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (p : Fin n → ℚ)
    (d : ℚ) (x : Fin n → ℚ) (μ : Fin m → ℚ) : Bool :=
  let low := d ^ 2 - tol * (1 + d ^ 2)
  let u := A.transpose *ᵥ μ
  let gap := u ⬝ᵥ p - μ ⬝ᵥ b
  (0 ≤ d && 0 ≤ tol && (∀ i, (A *ᵥ x) i ≤ b i + tol) && (∀ j, 0 ≤ μ j) &&
    |d ^ 2 - (p - x) ⬝ᵥ (p - x)| ≤ tol * (1 + d ^ 2) &&
    (low ≤ 0 || (u ⬝ᵥ u ≠ 0 && 0 ≤ gap && low * (u ⬝ᵥ u) ≤ gap ^ 2)) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

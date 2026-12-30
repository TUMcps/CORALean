module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.Global.LinProg.Certify.Operations.SolveQ
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether a number is `pᵀ Q⁻¹ p`, up to a tolerance

`y` with `Q y = p` is computed over ℚ and checked; the value is then `p ⬝ y`. It is the square of
the ellipsoidal norm of `p`, and the measure of the point `q + p` plus one.

## Inputs
* `tol` – relative tolerance
* `Q` – the shape matrix
* `p` – the offset
* `s` – the claimed value of `pᵀ Q⁻¹ p`

## Output
* whether `Q` is positive semi-definite, `p` in its range and `s` near the value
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

def Ellipsoid.checkQuadForm (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → ℚ)
    (s : ℚ) : Bool :=
  Ellipsoid.holdsOffset Q 0 &&
    match LinProg.solveQ (Array.ofFn fun i => Array.ofFn fun j => Q i j) (Array.ofFn p) n with
    | none => false
    | some y =>
      let y' : Fin n → ℚ := fun i => y.getD i 0
      (Q *ᵥ y' = p && |s - p ⬝ᵥ y'| ≤ tol * (|p ⬝ᵥ y'| + 1) : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

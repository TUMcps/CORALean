module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The inverse of a symmetric matrix is symmetric

## Inputs
* `Q` – the shape matrix
* `P` – the inverse

## Hypotheses
* `hQ` – `Q` is symmetric
* `h` – `Q P = 1`

## Conclusion
* `P` is symmetric
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.symm_of_mul_eq_one {Q P : Matrix (Fin n) (Fin n) ℚ} (hQ : Qᵀ = Q)
    (h : Q * P = 1) : -- --- CONCL ---
    Pᵀ = P := by -- --- PROOF ---
  have h1 : Pᵀ * Q = 1 := by
    have := congrArg transpose h
    rwa [transpose_mul, hQ, transpose_one] at this
  calc Pᵀ = Pᵀ * (Q * P) := by rw [h, mul_one]
    _ = P := by rw [← Matrix.mul_assoc, h1, one_mul]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

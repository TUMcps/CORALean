module

public import CORALean.ContSet.Ellipsoid.Float.Operations.InverseExact

@[expose] public section

/-!
# `checkLeastSquares`: an identified model against the least sum of squares

`identify` fits a model that is linear in its coefficients: row `k` of `X` holds the regressors of
data point `k` and row `k` of `Y` the outputs that follow, and the predictions `P` of the model
should make `‖P - Y‖²` as small as any `‖X W - Y‖²`. The check solves the normal equations exactly
over ℚ and accepts `P` if its sum of squares exceeds that of the solution by at most `tol`. It
refuses data whose regressors are linearly dependent.

## Inputs
* `tol` – tolerance
* `X` – regressors, one row per data point
* `Y` – outputs, one row per data point
* `P` – predictions of the model, one row per data point

## Output
* whether `P` fits as well as the least-squares coefficients, up to `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {N r q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether `‖P - Y‖²` is within `tol` of the sum of squares at the solution of the normal
equations. -/
def LinearSysDT.checkLeastSquares (tol : ℚ) (X : Matrix (Fin N) (Fin r) ℚ)
    (Y : Matrix (Fin N) (Fin q) ℚ) (P : Matrix (Fin N) (Fin q) ℚ) : Bool :=
  match Float.Ellipsoid.inverseExact (Xᵀ * X) with
  | none => false
  | some M =>
    let U := M * (Xᵀ * Y)                                   -- the least-squares solution
    -- its entries, computed once
    let entries := Array.ofFn fun a => Array.ofFn fun j => U a j
    let V : Matrix (Fin r) (Fin q) ℚ := fun a j => (entries.getD a #[]).getD j 0
    ((∀ a j, (Xᵀ * (X * V)) a j = (Xᵀ * Y) a j) ∧
      (∑ k, ∑ j, ((P - Y) k j) ^ 2) ≤ (∑ k, ∑ j, ((X * V - Y) k j) ^ 2) + tol : Bool)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

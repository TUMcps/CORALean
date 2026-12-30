module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsOffset
public import CORALean.ContSet.Ellipsoid.Float.Operations.InverseExact
public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Whether an ellipsoid holds the intersection of an ellipsoid and a strip

By the S-procedure with witnesses `a, b ≥ 0`: `a (E(x) - 1) + b (S(x) - 1) - (E₂(x) - 1) + tol` is
nonnegative for every `x`, as a matrix in `(1, x)`. An empty result has the target `E₂(x) - 1 = 1`.

## Inputs
* `m` – the confidence bound
* `tol` – tolerance on the quadratic form of the result
* `Q` – shape matrix of the ellipsoid
* `q` – its center
* `C` – matrix of the strip `(y - C x)ᵀ M (y - C x) ≤ 1`
* `y` – its center
* `M` – its weight
* `R` – the claimed result, shape and center; `none` for the empty set
* `a` – witness of the ellipsoid
* `b` – witness of the strip

## Output
* whether the certificate holds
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

def Ellipsoid.checkStrip {m : ℕ} (tol : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (C : Matrix (Fin m) (Fin n) ℚ) (y : Fin m → ℚ) (M : Matrix (Fin m) (Fin m) ℚ)
    (R : Option (Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ))) (a b : ℚ) : Bool :=
  -- the forms of the ellipsoid, the strip and the result
  let form (P : Matrix (Fin n) (Fin n) ℚ) (c : Fin n → ℚ) :=
    Ellipsoid.homogeneousForm (c ⬝ᵥ (P *ᵥ c) - 1) (P *ᵥ c) P
  let strip := Ellipsoid.homogeneousForm (y ⬝ᵥ (M *ᵥ y) - 1) (C.transpose *ᵥ (M *ᵥ y))
    (C.transpose * M * C)
  match Ellipsoid.inverseExact Q with
  | none => false
  | some P =>
    let target : Option (Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) := match R with
      | none => some (Ellipsoid.homogeneousForm 1 0 0)
      | some (Q2, q2) => (Ellipsoid.inverseExact Q2).bind fun P2 =>
          if Ellipsoid.holdsOffset Q2 0 then some (form P2 q2) else none
    match target with
    | none => false
    | some T =>
      (0 ≤ a && 0 ≤ b : Bool) && Ellipsoid.holdsOffset Q 0 &&
        Ellipsoid.holdsOffset (a • form P q + b • strip - T +
          Ellipsoid.homogeneousForm tol 0 0) 0

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

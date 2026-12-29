module

public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Operations.ShapeQ
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import CORALean.Global.StepOf
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Whether a direction is bad for the difference of two ellipsoids, exactly

CORA's `@ellipsoid/isBadDir`: `√(lᵀQ₁l) / √(lᵀQ₂l) > 1 / λ + tol` for the largest generalized
eigenvalue `λ` of `Q₂` against `Q₁`. With `m` the ratio, rounded down, less `tol`, that is
`λ > 1 / m`: some `v` has `vᵀQ₂v > vᵀQ₁v / m`.

## Inputs
* `tol` – tolerance
* `Q₁` – the shape matrix of the first
* `Q₂` – the shape matrix of the second
* `l` – the direction

## Output
* whether the direction is proved bad
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The largest multiple of `2⁻⁸⁰` whose square is at most `q`. -/
@[step_of Ellipsoid.isBadDirExact]
def Ellipsoid.step_sqrtDown (q : ℚ) : ℚ := Nat.sqrt ⌊q * 4 ^ 80⌋.toNat / 2 ^ 80


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.isBadDirExact (tol : ℚ) (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ) (l : Fin n → ℚ) :
    Bool :=
  let P₁ := Ellipsoid.shapeQ 0 Q₁
  let P₂ := Ellipsoid.shapeQ 0 Q₂
  let a := Ellipsoid.formQ P₁ l
  let b := Ellipsoid.formQ P₂ l
  -- without an extent of the second, every extent of the first is too much
  if b ≤ 0 then (0 < a : Bool) else
  let m := Ellipsoid.step_sqrtDown (a / b) - tol
  (0 ≤ a ∧ 0 < m : Bool) && match negativeDirection fun i j => P₁ i j / m - P₂ i j with
    | some v => (Ellipsoid.formQ P₁ v / m < Ellipsoid.formQ P₂ v : Bool)
    | none => false

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

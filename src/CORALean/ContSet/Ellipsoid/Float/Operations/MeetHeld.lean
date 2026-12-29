module

public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import CORALean.Global.StepOf
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Whether an ellipsoid is proved to hold the common points of ellipsoids and strips

Every set is a quadratic form in `(1, x)` that is at most zero in it: `(x - q)ᵀ P (x - q) - 1` with
the inverse `P` of the shape matrix, and `(aᵀ x - lo) (aᵀ x - hi)` for a strip. The ellipsoid holds
the common points if its form is at most a sum of theirs with weights that are not negative.

## Inputs
* `R` – the ellipsoid that is to hold them: its shape matrix, the inverse and its center
* `Es` – the ellipsoids, each with its weight
* `Ss` – the strips `lo ≤ aᵀ x ≤ hi` as `(a, lo, hi)`, each with its weight

## Output
* `true` if the weights prove it, `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The coefficients of the coordinate `a` of `x - q` in `(1, x)`. -/
@[step_of Ellipsoid.meetHeld]
def Ellipsoid.step_offset (q : Fin n → ℚ) (a : Fin n) : Fin (n + 1) → ℚ :=
  Fin.cons (-q a) fun j => if j = a then 1 else 0

/-- The form of the ellipsoid of center `q` and the inverse shape matrix `P`. -/
@[step_of Ellipsoid.meetHeld]
def Ellipsoid.step_form (P : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun i j =>
  (∑ a, ∑ b, step_offset q a i * P a b * step_offset q b j) - if i = 0 ∧ j = 0 then 1 else 0

/-- The form of a strip. -/
@[step_of Ellipsoid.meetHeld]
def Ellipsoid.step_strip (s : (Fin n → ℚ) × ℚ × ℚ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  let lo : Fin (n + 1) → ℚ := Fin.cons (-s.2.1) s.1
  let hi : Fin (n + 1) → ℚ := Fin.cons (-s.2.2) s.1
  fun i j => (lo i * hi j + hi i * lo j) / 2

/-- Whether `P` is symmetric and the inverse of `Q`. -/
@[step_of Ellipsoid.meetHeld]
def Ellipsoid.step_inverse (Q P : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (∀ i j, P i j = P j i : Bool) &&
    (∀ i k, ∑ j, Q i j * P j k = if i = k then 1 else 0 : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.meetHeld
    (R : Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ))
    (Es : List ((Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)) × ℚ))
    (Ss : List (((Fin n → ℚ) × ℚ × ℚ) × ℚ)) : Bool :=
  -- the inverses and the weights
  step_inverse R.1 R.2.1 && (Es.all fun E => step_inverse E.1.1 E.1.2.1 && (0 ≤ E.2 : Bool)) &&
    (Ss.all fun s => (0 ≤ s.2 : Bool)) &&
    -- the shape matrix of `R` is positive semi-definite
    (∀ i j, R.1 i j = R.1 j i : Bool) && (negativeDirection R.1).isNone &&
    -- the weighted forms less that of `R` are, too
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := fun i j =>
      (Es.map fun E => E.2 * step_form E.1.2.1 E.1.2.2 i j).sum +
        (Ss.map fun s => s.2 * step_strip s.1 i j).sum - step_form R.2.1 R.2.2 i j
    (∀ i j, D i j = D j i : Bool) && (negativeDirection D).isNone

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

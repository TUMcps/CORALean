module

public import CORALean.Global.StepOf
public import CORALean.ContSet.Ellipsoid.Float.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.NegativeDirection
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Whether an ellipsoid holds another, exactly

The ellipsoid of the shape `S` moved by `d` from the center lies in that of `Q` iff for some `p` in
`(0, 1)` the shape `d dᵀ / (1 - p) + S / p` of a set about both is at most `Q`; for `d = 0` iff
`S ⪯ Q`. The `p` is bisected: a direction `v` in which the difference is negative says on which side
the others are worth a try, or, `(|vᵀd| + √(vᵀSv))² > vᵀQv`, that no `p` is.

## Inputs
* `Q` – the shape matrix of the outer ellipsoid
* `d` – the center of the inner one less that of the outer one
* `S` – the shape matrix of the inner one

## Output
* whether a `p` is found; after 60 steps without one `false`, which proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The search between `lo` and `hi`. -/
@[step_of Ellipsoid.holdsShifted]
def Ellipsoid.step_search (Q S : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) :
    ℕ → ℚ → ℚ → Bool
  | 0, _, _ => false
  | k + 1, lo, hi =>
    let p := (lo + hi) / 2
    match negativeDirection fun i j => Q i j - d i * d j / (1 - p) - S i j / p with
    | none => true
    | some v =>
      let a := (∑ i, d i * v i) ^ 2
      let b := Ellipsoid.formQ S v
      let c := Ellipsoid.formQ Q v
      -- the set reaches further along `v` than the ellipsoid
      if c < a + b ∨ (c - a - b) ^ 2 < 4 * a * b then false
      -- the side on which `a / (1 - p) + b / p` is less
      else if b / p ^ 2 < a / (1 - p) ^ 2 then Ellipsoid.step_search Q S d k lo p
      else Ellipsoid.step_search Q S d k p hi


-- =====================================  MAIN DEFINITION  ====================================== --

def Ellipsoid.holdsShifted (Q : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (S : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (∀ i j, Q i j = Q j i ∧ S i j = S j i : Bool) &&
    if d = 0 then (negativeDirection fun i j => Q i j - S i j).isNone
    else Ellipsoid.step_search Q S d 60 0 1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

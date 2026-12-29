module

public import CORALean.Global.StepOf
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Whether a rational matrix is positive semi-definite, exactly

For a symmetric matrix `M`, by symmetric elimination:
`xᵀ M x = a (x₀ + rᵀ y / a)² + yᵀ (M' - r rᵀ / a) y` for the first pivot `a`, its row `r` and the
rest `M'`. A negative pivot, or a pivot zero in a row that is not, gives a
direction `v` with `vᵀ M v < 0`; with neither the matrix is positive semi-definite.

## Inputs
* none

## Output
* a direction in which the form is negative, none if there is none
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The matrix of stored entries: a later step reads each and does not compute it again. -/
@[step_of negativeDirection]
def negativeDirection.step_read {n : ℕ} (A : Array (Array ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (A.getD i #[]).getD j 0


-- =====================================  MAIN DEFINITION  ====================================== --

def negativeDirection : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → Option (Fin n → ℚ)
  | 0, _ => none
  | n + 1, M =>
    let a := M 0 0
    if a < 0 then some (Fin.cons 1 0)
    else if a = 0 then
      -- an entry beside a pivot zero: far along the pivot the form is negative
      match (List.finRange n).find? fun j => (M 0 j.succ ≠ 0 : Bool) with
      | some j => some (Fin.cons (-(M j.succ j.succ + 1) / (2 * M 0 j.succ)) (Pi.single j 1))
      | none => (negativeDirection fun i j => M i.succ j.succ).map fun v => Fin.cons 0 v
    else
      -- the complement of the pivot, and a direction of it lifted to the whole
      let A := Array.ofFn fun i => Array.ofFn fun j =>
        M i.succ j.succ - M 0 i.succ * M 0 j.succ / a
      (negativeDirection (negativeDirection.step_read A)).map fun v =>
          Fin.cons (-(∑ j, M 0 j.succ * v j) / a) v

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

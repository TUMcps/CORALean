module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Whether halfspace pieces lie in a polytope and outside the interior of another

A polytope is a list of rows `(a, β)` for `a ⬝ x ≤ β`. A row is implied by the rows of a piece
by nonnegative multipliers; what is left over is bounded by the box `|x i| ≤ M`.

## Inputs
* `tol` – tolerance on a row
* `M` – bound of the coordinates
* `pieces` – the pieces of the difference
* `P` – the minuend
* `S` – the subtrahend
* `wit` – per piece the multipliers for every row of `P`, a row of `S` and its multipliers

## Output
* whether every piece is implied to lie in `P` and beyond a row of `S`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether the multipliers `μ` prove `a ⬝ x ≤ β + tol` from the rows `R`, within the box. -/
@[step_of HPolytope.checkDifference]
def HPolytope.step_implied (tol M : ℚ) (R : List ((Fin n → ℚ) × ℚ)) (a : Fin n → ℚ) (β : ℚ)
    (μ : List ℚ) : Bool :=
  ((∀ c ∈ μ, 0 ≤ c) &&
    (∑ j : Fin R.length, μ.getD j 0 * R[j].2) +
      M * ∑ i, |a i - ∑ j : Fin R.length, μ.getD j 0 * R[j].1 i| ≤ β + tol : Bool)


-- =====================================  MAIN DEFINITION  ====================================== --

def HPolytope.checkDifference (tol M : ℚ) (pieces : List (List ((Fin n → ℚ) × ℚ)))
    (P S : List ((Fin n → ℚ) × ℚ)) (wit : List (List (List ℚ) × ℕ × List ℚ)) : Bool :=
  (0 ≤ M && ∀ k : Fin pieces.length,
    let w := wit.getD k ([], 0, [])
    (∀ r : Fin P.length,
      HPolytope.step_implied tol M pieces[k] P[r].1 P[r].2 (w.1.getD r []) = true) ∧
    ∃ j : Fin S.length, (j : ℕ) = w.2.1 ∧
      HPolytope.step_implied tol M pieces[k] (-S[j].1) (-S[j].2) w.2.2 = true : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

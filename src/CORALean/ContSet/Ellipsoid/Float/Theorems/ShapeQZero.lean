module

public import CORALean.ContSet.Ellipsoid.Float.Operations.ShapeQ
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Without a tolerance the grown shape matrix is the stored one

## Inputs
* `Q` – a shape matrix

## Hypotheses
* `symm` – it is symmetric

## Conclusion
* it is not changed
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.shapeQ_zero {Q : Matrix (Fin n) (Fin n) ℚ}
    (symm : ∀ i j, Q i j = Q j i) :
    Ellipsoid.shapeQ 0 Q = Q := by
  funext i j
  -- the mean of two equal entries
  rw [Ellipsoid.shapeQ, ← symm i j, min_eq_left (by norm_num)]
  ring

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.Basic

@[expose] public section

/-!
# `ContDynamics/LinearSys/MatExp/Theorems`: small declarations

The diagonal similarity `S⁻¹ M S` of a sum.

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {n : ℕ}


-- ==================================  `MatExp.scaleConj_add`  ================================== --
-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The similarity is additive. -/
theorem MatExp.scaleConj_add (s : Fin n → ℝ) (M N : Mat ℝ n n) :
    MatExp.scaleConj s (M + N)
      = MatExp.scaleConj s M + MatExp.scaleConj s N := by
  simp only [MatExp.scaleConj, Matrix.mul_add, Matrix.add_mul]


end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

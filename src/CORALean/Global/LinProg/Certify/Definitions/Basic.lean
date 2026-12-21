module

public import CORALean.Global.LinProg.LinearProgram
public import CORALean.Global.Float.Interfaces
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `Global/LinProg/Certify/Definitions`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

namespace LinProg

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =========================================  `costOf`  ========================================= --
-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The real value `Σⱼ cⱼ xⱼ` of the cost `c` at `x`, an entry missing from `c` read as `zero`. -/
noncomputable def costOf {n : ℕ} (c : Array 𝕋) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, toReal (c.getD j zero) * x j

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

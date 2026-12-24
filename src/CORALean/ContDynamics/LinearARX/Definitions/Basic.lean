module

public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `LinearARX/Definitions`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --


namespace CORALean

open CORALean.Float

variable {𝕋 : Type}


-- ==================================  `LinearARX.OutputMaps`  ================================== --
-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The maps of one time point: of the first `p` outputs and of every input. -/
structure LinearARX.OutputMaps (𝕋 : Type) (q m p : ℕ) where
  C : Interval (Mat 𝕋 q (p * q))
  D : ℕ → Interval (Mat 𝕋 q m)


end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

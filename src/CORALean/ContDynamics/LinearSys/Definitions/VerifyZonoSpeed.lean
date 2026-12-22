module

public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# What the curvature from the speed needs

Over a step, the flow of `ẋ = Ax + u₀` from `z` leaves the line between its ends by
`F_τ z + G_τ u₀ = G_τ (A z + u₀)`. The right side needs the system besides the correction matrix
`[G]`; a level of the zonotope reach (`LinearSys.VerifyZonoLevel`) carries both where a step is to
bound the curvature from the speed `A z + u₀`.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The system and the input's correction matrix at a step size, for `n` states. -/
structure LinearSys.VerifyZonoSpeed (𝕋 : Type) (n : ℕ) where
  /-- The system matrix. -/
  A : Mat 𝕋 n n
  /-- The box of the constant input. -/
  u₀ : Interval (Mat 𝕋 n 1)
  /-- The correction matrix `[G]` of the constant input. -/
  G : Interval (Mat 𝕋 n n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyInputSolution
public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZonoSpeed

@[expose] public section

/-!
# The enclosures of one step size of the zonotope reach

What a step of size `Δt` of `LinearSys.verifyZonoStepFloat` needs besides the state, all of it a
function of the system and `Δt`: the ball `D ± r` of `e^{AΔt}` in the scales of `A`, the boxes of
the input's solution over the step, the box of the constant input's curvature `[G] u₀` and the
correction matrix `[F]` of the state. Steps of one size share it. For the curvature from the speed
`A x + u₀` (`LinearSys.VerifyZonoSpeed`) it also holds the system and `[G]` itself.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The enclosures at the step size `Δt`, for `n` states and `p` input generators. -/
structure LinearSys.VerifyZonoLevel (𝕋 : Type) (n p : ℕ) where
  /-- The step size. -/
  Δt : 𝕋
  /-- The center of the ball of `e^{AΔt}`. -/
  D : Mat 𝕋 n n
  /-- Its radius in the scales of `A`. -/
  r : 𝕋
  /-- The boxes of the input's solution over the step. -/
  I : LinearSys.VerifyInputSolution 𝕋 n p
  /-- The box of the constant input's curvature `[G] u₀`. -/
  gu : Interval (Mat 𝕋 n 1)
  /-- The correction matrix `[F]` of the state (`0` where only propagation was asked for). -/
  F : Interval (Mat 𝕋 n n)
  /-- The curvature from the speed, where it is asked for; else it is `[F] x + [G] u₀`. -/
  speed : Option (LinearSys.VerifyZonoSpeed 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

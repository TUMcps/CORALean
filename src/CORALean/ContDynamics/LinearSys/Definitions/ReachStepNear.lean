module

public import CORALean.ContDynamics.LinearSys.Definitions.ReachStateNear
public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The sets of one step with the state

The reachable set over the step, the one at its end, and the state for the next step.

## Inputs
* `𝕋` – format of the floats
* `n` – dimension

## Output
* structure of the parts
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The sets of a step and its state. -/
structure LinearSys.ReachStepNear (𝕋 : Type) (n : ℕ) where
  /-- The reachable set over the step. -/
  Rti : Zonotope (Vec 𝕋 n)
  /-- The reachable set at the end of the step. -/
  Rtp : Zonotope (Vec 𝕋 n)
  /-- The state for the next step. -/
  state : LinearSys.ReachStateNear 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

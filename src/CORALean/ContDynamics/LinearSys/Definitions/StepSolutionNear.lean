module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# A solution of one step

The set at the end of the step, the set over it, and the curvature term it contains.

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

/-- The parts of a solution. -/
structure LinearSys.StepSolutionNear (𝕋 : Type) (n : ℕ) where
  /-- The set at the end of the step. -/
  timePoint : Zonotope (Vec 𝕋 n)
  /-- The set over the step. -/
  timeInterval : Zonotope (Vec 𝕋 n)
  /-- The curvature term. -/
  curvature : Zonotope (Vec 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

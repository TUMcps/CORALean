module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The state of the propagation of reachable sets

What `initReach` and `post` of CORA.cpp hand to the next step: the homogeneous sets over the step
and at its end, the last mapped input solution, the sum of the input solutions and the constant
part.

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

/-- The state between two steps. -/
structure LinearSys.ReachStateNear (𝕋 : Type) (n : ℕ) where
  /-- The homogeneous and constant part over the step. -/
  hom : Zonotope (Vec 𝕋 n)
  /-- The same at the end of the step. -/
  homTp : Zonotope (Vec 𝕋 n)
  /-- The input solution of one step, mapped to this one. -/
  aux : Zonotope (Vec 𝕋 n)
  /-- The sum of the input solutions. -/
  par : Zonotope (Vec 𝕋 n)
  /-- The solution of the constant input over one step. -/
  trans : Zonotope (Vec 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

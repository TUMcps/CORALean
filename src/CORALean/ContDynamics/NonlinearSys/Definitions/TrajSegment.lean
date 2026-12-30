module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# A segment of a simulated trajectory

The step size of the reach, the constant input, the simulated state at the end and, if the segment
does not continue the one before, the point it starts at.

## Inputs
* `𝕋` – scalar
* `n` – dimension of the state
* `m` – dimension of the input

## Output
* the segment
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A segment of a simulated trajectory. -/
structure NonlinearSys.TrajSegment (𝕋 : Type) (n m : ℕ) where
  Δt : 𝕋
  u : Vec 𝕋 m
  x : Vec 𝕋 n
  restart : Option (Vec 𝕋 n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

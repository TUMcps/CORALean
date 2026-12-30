module

public import CORALean.Specification.STL.Definitions.TimeAt

@[expose] public section

/-!
# Small definitions of the temporal logic

The real times a `TimeAt` stands for: the one point, or the times of the window.

## Inputs
* none

## Output
* the set of times
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  `STL.TimeAt.set`  ===================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The times a `TimeAt` stands for. -/
def STL.TimeAt.set : STL.TimeAt 𝕋 → Set ℝ
  | .point t => {toReal t}
  | .window I => I.set

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

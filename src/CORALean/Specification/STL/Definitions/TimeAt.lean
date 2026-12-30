module

public import CORALean.Specification.STLInterval.STLInterval

@[expose] public section

/-!
# `STL.TimeAt`

The time at which `getTimes` looks at a part of a formula: a point, or a window once an operator
with a window has passed.

## Inputs
* none

## Output
* the type
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- The time a part is looked at: a point, or a window once an operator with a window passed. -/
inductive STL.TimeAt (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
  | point (t : 𝕋)
  | window (I : STLInterval 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

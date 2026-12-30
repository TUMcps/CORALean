module

public import CORALean.Specification.STLInterval.Instances
public import CORALean.Specification.STLInterval.STLInterval

@[expose] public section

/-!
# Whether a time interval contains `0`

`contains(I,0)` of `stlInterval` at tolerance `0`: the interval is nonempty and its lower end is a
closed `0`. Time stamps are compared exactly.

## Inputs
* none

## Output
* whether `0 ∈ I`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether `0` is a time of `I`. -/
def STLInterval.containsZero : STLInterval 𝕋 → Bool
  | .empty => false
  | .nonempty l _ lc _ _ _ _ => lc && decide (toReal l = toReal (0 : 𝕋))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

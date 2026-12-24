module

public import CORALean.Global.Float.Instances.Rational.Instances
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# The exact rational a scalar denotes

`toExact` decodes a stored number (`ToRat`) into the scalar whose operations are exact
(`ExactRat`). It denotes the same real.

## Inputs
* `x` – stored number

## Output
* the same number as an exact rational
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The number a scalar denotes, exact. -/
def toExact (x : 𝕋) : ExactRat := ⟨ToRat.toRat x⟩


/-- It denotes the same real. -/
theorem toReal_toExact (x : 𝕋) :
    SoundFloatArithmetic.toReal (toExact x) = SoundFloatArithmetic.toReal x :=
  ToRat.toReal_toRat x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

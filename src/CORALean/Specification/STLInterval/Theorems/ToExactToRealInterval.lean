module

public import CORALean.Specification.STLInterval.Operations.ToExact
public import CORALean.Specification.STLInterval.Operations.ToRealInterval

@[expose] public section

/-!
# The exact bounds denote the same interval

Read as reals, the interval with exact rational bounds is the interval read as reals.

## Inputs
* `I` – time interval

## Hypotheses
* none

## Conclusion
* both intervals over the reals are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem STLInterval.toExact_toRealInterval (I : STLInterval 𝕋) :
    I.toExact.toRealInterval = I.toRealInterval := by
  rcases I with _ | ⟨l, _ | u, lc, rc, h1, h2, h3⟩
  · rfl
  · simp only [STLInterval.toExact, STLInterval.toRealInterval, toReal_toExact]
  · simp only [STLInterval.toExact, STLInterval.toRealInterval, toReal_toExact]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

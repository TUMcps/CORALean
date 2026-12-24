module

public import CORALean.Global.Float.ToExact
public import CORALean.Specification.KleeneSignal.Operations.Basic
public import CORALean.Specification.PointSegmentSignal.Theorems.MapTimeToExact

@[expose] public section

/-!
# Exact time stamps denote the same signal

Read as reals, the signal with its time stamps as exact rationals is the signal read as reals.

## Inputs
* `s` – signal

## Hypotheses
* none

## Conclusion
* both signals over the reals are equal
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

theorem KleeneSignal.mapTime_toExact (s : KleeneSignal 𝕋) :
    (s.mapTime toExact).mapTime toReal = s.mapTime toReal := by
  simp only [KleeneSignal.mapTime, PointSegmentSignal.mapTime_toExact]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

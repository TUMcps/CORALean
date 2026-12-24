module

public import CORALean.Specification.PointSegmentSignal.Operations.UntilExact
public import CORALean.Specification.PointSegmentSignal.Theorems.MapTimeToExact
public import CORALean.Specification.PointSegmentSignal.Theorems.UntilFloatExactRat
public import CORALean.Specification.STLInterval.Theorems.ToExactToRealInterval

@[expose] public section

/-!
# `PointSegmentSignal.untilExact` is the until over the reals

The exact rationals denote the stored time stamps, and the until over them is that over the reals
(`untilFloat_exactRat`).

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* none

## Conclusion
* a valid signal that equals the until over ℝ at every time from 0 on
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

theorem PointSegmentSignal.untilExact_exact (lhs rhs : PointSegmentSignal 𝕋)
    (U : STLInterval 𝕋) : -- --- CONCL ---
    ((lhs.untilExact U rhs).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((lhs.untilExact U rhs).mapTime toReal).at t
        = ((lhs.mapTime toReal).until U.toRealInterval
          (rhs.mapTime toReal)).at t := by -- --- PROOF ---
  rw [← U.toExact_toRealInterval, ← lhs.mapTime_toExact, ← rhs.mapTime_toExact]
  exact PointSegmentSignal.untilFloat_exactRat _ _ _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Specification.PointSegmentSignal.Theorems.IntervalUntilFloatSpec
public import CORALean.Specification.PointSegmentSignal.Theorems.UntilFloatInner
public import CORALean.Specification.PointSegmentSignal.Theorems.UntilFloatOuter
public import CORALean.Specification.STLInterval.Theorems.Basic
public import CORALean.Specification.STLInterval.Theorems.SetMinusInwardInner
public import CORALean.Specification.STLInterval.Theorems.SetMinusOuter

@[expose] public section

/-!
# Over exact rationals the until is that over the reals

The one time shift `minus` is inner and outer at once there (`STLInterval.minus_exactRat`), so the
until is true only where the exact one is (`untilFloat_inner`) and wherever it is
(`untilFloat_outer`).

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem PointSegmentSignal.untilFloat_exactRat (lhs rhs : PointSegmentSignal ExactRat)
    (U : STLInterval ExactRat) : -- --- CONCL ---
    ((lhs.untilFloat STLInterval.minus U rhs).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((lhs.untilFloat STLInterval.minus U rhs).mapTime toReal).at t
        = ((lhs.mapTime toReal).until U.toRealInterval
          (rhs.mapTime toReal)).at t := by -- --- PROOF ---
  refine ⟨(PointSegmentSignal.intervalUntilFloat_spec _ _ _ _).2.1, fun t ht => ?_⟩
  refine Bool.eq_iff_iff.mpr ⟨PointSegmentSignal.untilFloat_inner _ (fun I J => ?_) _ _ _ t ht,
    PointSegmentSignal.untilFloat_outer _ STLInterval.set_minus_outer _ _ _ t ht⟩
  rw [STLInterval.minus_exactRat]
  exact STLInterval.set_minusInward_inner I J

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

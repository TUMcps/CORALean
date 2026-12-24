module

public import CORALean.Specification.KleeneSignal.Operations.UntilExact
public import CORALean.Specification.KleeneSignal.Theorems.MapTimeToExact
public import CORALean.Specification.KleeneSignal.Theorems.UntilFloatExactRat
public import CORALean.Specification.STLInterval.Theorems.ToExactToRealInterval

@[expose] public section

/-!
# `KleeneSignal.untilExact` is the until over the reals

The exact rationals denote the stored time stamps, and the until over them is that over the reals
(`untilFloat_exactRat`).

## Inputs
* `lhs` – left signal
* `rhs` – right signal
* `U` – time interval

## Hypotheses
* `hl` – the left signal read as reals is valid
* `hr` – the right signal read as reals is valid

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

theorem KleeneSignal.untilExact_exact (lhs rhs : KleeneSignal 𝕋)
    (hl : (lhs.mapTime toReal).IsValid) (hr : (rhs.mapTime toReal).IsValid)
    (U : STLInterval 𝕋) : -- --- CONCL ---
    ((lhs.untilExact U rhs).mapTime toReal).IsValid ∧ ∀ t : ℝ, 0 ≤ t →
      ((lhs.untilExact U rhs).mapTime toReal).at t
        = ((lhs.mapTime toReal).until U.toRealInterval
          (rhs.mapTime toReal)).at t := by -- --- PROOF ---
  rw [← lhs.mapTime_toExact] at hl ⊢
  rw [← rhs.mapTime_toExact] at hr ⊢
  rw [← U.toExact_toRealInterval]
  exact KleeneSignal.untilFloat_exactRat _ _ hl hr _

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

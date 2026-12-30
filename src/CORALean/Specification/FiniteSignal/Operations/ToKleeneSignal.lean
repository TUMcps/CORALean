module

public import CORALean.Global.Float.TimeOrder
public import CORALean.Specification.FiniteSignal.FiniteSignal
public import CORALean.Specification.KleeneSignal.Operations.Basic
public import CORALean.Specification.STLInterval.Operations.StlInterval

@[expose] public section

/-!
# The signal of a finite signal of Kleene values, as points and segments

`aux_points` of CORA.cpp's `evaluate_signal`: the value of every cell `[tᵢ₋₁, tᵢ)` (the first from
`0`), and the last value at every later time, which nothing within the signal's duration reads.

## Inputs
* `s` – finite signal

## Output
* the signal of the same values
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cells `[lo, hi)` with their values set one after the other. -/
@[step_of FiniteSignal.toKleeneSignal]
def FiniteSignal.step_setCells : KleeneSignal 𝕋 → 𝕋 → List (𝕋 × Kleene) → KleeneSignal 𝕋
  | sig, _, [] => sig
  | sig, lo, (hi, v) :: rest =>
    let next : KleeneSignal 𝕋 :=
      if h : ExactLe.le zero lo = true then
        sig.set (STLInterval.stlInterval lo (some hi) true false
          (by rw [ExactLe.le_iff, toReal_zero] at h; exact h)) v
      else sig
    FiniteSignal.step_setCells next hi rest


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The point-and-segment signal of a finite signal. -/
def FiniteSignal.toKleeneSignal (s : FiniteSignal 𝕋 Kleene) : KleeneSignal 𝕋 :=
  -- 1. the last value everywhere, 2. then the cells from `0` on
  let last := s.value.getLast?.getD Kleene.uu
  FiniteSignal.step_setCells (KleeneSignal.indicator STLInterval.empty last last) zero
    (s.time.zip s.value)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

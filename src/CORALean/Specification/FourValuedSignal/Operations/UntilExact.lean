module

public import CORALean.Specification.FourValuedSignal.Operations.Basic
public import CORALean.Specification.FourValuedSignal.Operations.UntilFloat
public import CORALean.Specification.STLInterval.Operations.ToExact

@[expose] public section

/-!
# The until of four-valued signals without rounding

`sig = until(lhs,interval,rhs)` with time stamps in `𝕋`, computed on the exact rationals they
denote: the algorithm of `untilFloat`, whose only rounding is the difference of time stamps, at a
scalar that rounds nothing. The result is the until over the reals at every time
(`untilExact_exact`). Its time stamps are differences of the stored ones, so they are exact
rationals and need not be numbers of the format.

## Inputs
* `lhs` – left signal
* `interval` – time interval
* `rhs` – right signal

## Output
* the until signal with exact time stamps, or none if CORA throws
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `sig = until(lhs,interval,rhs)` over the exact rationals. -/
def FourValuedSignal.untilExact (lhs : FourValuedSignal 𝕋) (interval : STLInterval 𝕋)
    (rhs : FourValuedSignal 𝕋) : Option (FourValuedSignal ExactRat) :=
  (lhs.mapTime toExact).untilFloat interval.toExact (rhs.mapTime toExact)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

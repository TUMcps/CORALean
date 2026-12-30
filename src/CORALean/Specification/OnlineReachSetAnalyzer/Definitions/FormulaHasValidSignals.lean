module

public import CORALean.Specification.FiniteSignal.Definitions.IsValid
public import CORALean.Specification.FiniteSignal.Operations.Basic
public import CORALean.Specification.Kleene.Operations.Basic
public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.Formula

@[expose] public section

/-!
# Every proposition of a formula has a valid signal

## Inputs
* none

## Output
* the constructor's checks pass on the signal of every proposition
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The signals of the propositions, read as reals, are valid. -/
def OnlineReachSetAnalyzer.Formula.HasValidSignals :
    OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene) → Prop
  | .tt | .ff => True
  | .ap _ s => (s.mapTime toReal).IsValid
  | .not φ => HasValidSignals φ
  | .and φ ψ | .or φ ψ | .until _ φ ψ => HasValidSignals φ ∧ HasValidSignals ψ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.Instances.Rational.Instances
public import CORALean.Global.Float.ToExact
public import CORALean.Specification.FiniteSignal.Operations.Basic
public import CORALean.Specification.FiniteSignal.Operations.ToKleeneSignal
public import CORALean.Specification.KleeneSignal.Operations.And
public import CORALean.Specification.KleeneSignal.Operations.Or
public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpenFloat
public import CORALean.Specification.OnlineReachSetAnalyzer.Definitions.Formula
public import CORALean.Specification.STLInterval.Operations.ToExact

@[expose] public section

/-!
# The signal of a formula on the signals of its propositions, without rounding

CORA.cpp's `Stl::evaluate_signal` over the exact rationals: the signals of the propositions as
points and segments (`FiniteSignal.toKleeneSignal`), `~`, `&` and `|` at every time, and the
half-open until of Kleene signals (`KleeneSignal.untilHalfOpenFloat`, exact over the rationals).

## Inputs
* none

## Output
* the Kleene signal of the formula
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The signal of the formula on the signals of its propositions. -/
def OnlineReachSetAnalyzer.Formula.evaluateExact :
    OnlineReachSetAnalyzer.Formula 𝕋 (FiniteSignal 𝕋 Kleene) → KleeneSignal ExactRat
  | .tt => KleeneSignal.indicator STLInterval.empty .tt .tt
  | .ff => KleeneSignal.indicator STLInterval.empty .ff .ff
  | .ap _ s => (s.mapTime toExact).toKleeneSignal
  | .not φ => φ.evaluateExact.not
  | .and φ ψ => KleeneSignal.and_ ![φ.evaluateExact, ψ.evaluateExact]
  | .or φ ψ => KleeneSignal.or_ ![φ.evaluateExact, ψ.evaluateExact]
  | .until I φ ψ => φ.evaluateExact.untilHalfOpenFloat I.toExact ψ.evaluateExact

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

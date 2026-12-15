module

public import CORALean.Specification.KleeneSignal.KleeneSignal
public import CORALean.Specification.KleeneSignal.Operations.ToBoolSignal
public import CORALean.Specification.PointSegmentSignal.Operations.Combine
public import CORALean.Specification.PointSegmentSignal.Operations.UntilFloat
public import CORALean.Specification.STLInterval.Operations.Minus
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The until of three-valued signals in CORA.cpp's order

CORA.cpp's `KleeneSignal::until`: the untils of the two Boolean refinements (unknown read as false
and as true), unknown where they differ. Both time shifts are `minus`, which rounds to nearest at
`nearest` as CORA.cpp does; `KleeneSignal.untilFloat` shifts the minimal refinement inward instead
and is the sound form (`untilFloat_sound`). The maximal refinement is shifted as there, so where
this signal is `False` the exact one is `False` too (`untilCora_ff`).

## Inputs
* `lhs` – left signal
* `interval` – time interval
* `rhs` – right signal

## Output
* the until signal
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `until(I, rhs)` of Kleene signals: both refinements shifted by `minus`. -/
def KleeneSignal.untilCora (lhs : KleeneSignal 𝕋) (interval : STLInterval 𝕋)
    (rhs : KleeneSignal 𝕋) : KleeneSignal 𝕋 :=
  -- 1. low: the until of the refinements with unknown read as false
  let lhsMinRefinement := lhs.toBoolSignal false
  let rhsMinRefinement := rhs.toBoolSignal false
  let minUntil := lhsMinRefinement.untilFloat STLInterval.minus interval rhsMinRefinement
  -- 2. high: the until of the refinements with unknown read as true
  let lhsMaxRefinement := lhs.toBoolSignal true
  let rhsMaxRefinement := rhs.toBoolSignal true
  let maxUntil := lhsMaxRefinement.untilFloat STLInterval.minus interval rhsMaxRefinement
  -- 3. unknown where low and high differ
  let unk := PointSegmentSignal.combine
    (fun (args : Fin 2 → Bool) (_ : Unit) => decide (args 0 ≠ args 1)) ![minUntil, maxUntil] ()
  ⟨minUntil, unk⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

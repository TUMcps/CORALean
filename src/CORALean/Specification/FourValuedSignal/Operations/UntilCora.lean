module

public import CORALean.Specification.FourValuedSignal.FourValuedSignal
public import CORALean.Specification.FourValuedSignal.Operations.ToKleeneSignal
public import CORALean.Specification.KleeneSignal.Operations.Basic
public import CORALean.Specification.KleeneSignal.Operations.Combine
public import CORALean.Specification.KleeneSignal.Operations.UntilCora
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The until of four-valued signals in CORA.cpp's order

CORA.cpp's `FourValuedSignal::until`: the Kleene untils of the two refinements (inconclusive read
as `False` and as `True`) by `KleeneSignal.untilCora`, inconclusive where they differ. It differs
from `FourValuedSignal.untilFloat`, the sound form, only in the shift of the minimal Boolean
refinements, `minus` (nearest at `nearest`) instead of `minusInward`. `none` is the
`toBoolSignal()` error, which a valid pair of untils does not raise.

## Inputs
* `lhs` – left signal
* `interval` – time interval
* `rhs` – right signal

## Output
* the until signal, or none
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

/-- CORA.cpp's `until(I, rhs)` of four-valued signals, with `KleeneSignal.untilCora`. -/
def FourValuedSignal.untilCora (lhs : FourValuedSignal 𝕋) (interval : STLInterval 𝕋)
    (rhs : FourValuedSignal 𝕋) : Option (FourValuedSignal 𝕋) :=
  -- 1. low: the Kleene until of the refinements with inconclusive read as False
  let lhsMinRefinement := lhs.toKleeneSignal Kleene.ff
  let rhsMinRefinement := rhs.toKleeneSignal Kleene.ff
  let minUntil := lhsMinRefinement.untilCora interval rhsMinRefinement
  -- 2. high: the Kleene until of the refinements with inconclusive read as True
  let lhsMaxRefinement := lhs.toKleeneSignal Kleene.tt
  let rhsMaxRefinement := rhs.toKleeneSignal Kleene.tt
  let maxUntil := lhsMaxRefinement.untilCora interval rhsMaxRefinement
  -- 3. inconclusive where low and high differ
  let inc := (KleeneSignal.combine (fun (args : Fin 2 → Kleene) (_ : Unit) =>
    Kleene.fromBool (decide (args 0 ≠ args 1))) ![minUntil, maxUntil] ()).toBoolSignal?
  inc.map fun inc => ⟨minUntil, inc⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

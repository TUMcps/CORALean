module

public import CORALean.Specification.FourValuedSignal.FourValuedSignal
public import CORALean.Specification.FourValuedSignal.Operations.ToKleeneSignal
public import CORALean.Specification.KleeneSignal.Operations.Basic
public import CORALean.Specification.KleeneSignal.Operations.Combine
public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpenFloat

@[expose] public section

/-!
# The four-valued half-open until over a float scalar

The half-open Kleene until `KleeneSignal.untilHalfOpenFloat` of the lower refinements (inconclusive
as false) and of the upper ones, joined to inconclusive where they differ, as [1, Sec. 4.3
(operators)] does for its strict until. This is the until of a node of the online analyzer.

## Inputs
* `lhs` – left signal
* `interval` – time interval
* `rhs` – right signal

## Output
* the until signal, or none if `toBoolSignal()` throws

## References

* [1] [F. Lercher and M. Althoff. "Using Four-Valued Signal Temporal Logic for Incremental
      Verification of Hybrid Systems". Computer Aided Verification,
      2024.](../../../../../references/2024/lercher-cav-four-valued-stl.md)
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The half-open until, the Kleene untils of the two refinements joined. -/
def FourValuedSignal.untilHalfOpenFloat (lhs : FourValuedSignal 𝕋) (interval : STLInterval 𝕋)
    (rhs : FourValuedSignal 𝕋) : Option (FourValuedSignal 𝕋) :=
  -- 1. minUntil of the refinements with inconclusive mapped to False
  let minUntil := (lhs.toKleeneSignal Kleene.ff).untilHalfOpenFloat interval
    (rhs.toKleeneSignal Kleene.ff)
  -- 2. maxUntil of the refinements with inconclusive mapped to True
  let maxUntil := (lhs.toKleeneSignal Kleene.tt).untilHalfOpenFloat interval
    (rhs.toKleeneSignal Kleene.tt)
  -- 3. inconclusive where the two differ
  let inc := (KleeneSignal.combine (fun (args : Fin 2 → Kleene) (_ : Unit) =>
    Kleene.fromBool (decide (args 0 ≠ args 1))) ![minUntil, maxUntil] ()).toBoolSignal?
  inc.map fun inc => ⟨minUntil, inc⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

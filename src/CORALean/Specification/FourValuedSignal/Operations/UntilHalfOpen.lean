module

public import CORALean.Specification.FourValuedSignal.FourValuedSignal
public import CORALean.Specification.FourValuedSignal.Operations.ToKleeneSignal
public import CORALean.Specification.KleeneSignal.Operations.Basic
public import CORALean.Specification.KleeneSignal.Operations.Combine
public import CORALean.Specification.KleeneSignal.Operations.UntilHalfOpen

@[expose] public section

/-!
# The four-valued half-open until

The half-open Kleene until `KleeneSignal.untilHalfOpen` of the lower refinements (inconclusive as
false) and of the upper ones, joined to inconclusive where they differ, as [1, Sec. 4.3 (operators)]
does for its strict until. `&` and `|` are taken before the join: after it they lose `Unknown`. This
is the until of a node of the online analyzer. Real-only, a specification: it denotes the until over
real time.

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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The half-open until, the Kleene untils of the two refinements joined. -/
noncomputable def FourValuedSignal.untilHalfOpen (lhs : FourValuedSignal ℝ)
    (interval : STLInterval ℝ)
    (rhs : FourValuedSignal ℝ) : Option (FourValuedSignal ℝ) :=
  -- 1. minUntil of the refinements with inconclusive mapped to False
  let minUntil := (lhs.toKleeneSignal Kleene.ff).untilHalfOpen interval
    (rhs.toKleeneSignal Kleene.ff)
  -- 2. maxUntil of the refinements with inconclusive mapped to True
  let maxUntil := (lhs.toKleeneSignal Kleene.tt).untilHalfOpen interval
    (rhs.toKleeneSignal Kleene.tt)
  -- 3. inconclusive where the two differ
  let inc := (KleeneSignal.combine (fun (args : Fin 2 → Kleene) (_ : Unit) =>
    Kleene.fromBool (decide (args 0 ≠ args 1))) ![minUntil, maxUntil] ()).toBoolSignal?
  inc.map fun inc => ⟨minUntil, inc⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

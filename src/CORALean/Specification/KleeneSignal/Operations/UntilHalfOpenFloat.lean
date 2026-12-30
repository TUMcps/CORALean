module

public import CORALean.Specification.KleeneSignal.Operations.And
public import CORALean.Specification.KleeneSignal.Operations.Or
public import CORALean.Specification.KleeneSignal.Operations.UntilFloat
public import CORALean.Specification.STLInterval.Operations.ContainsZero

@[expose] public section

/-!
# The half-open until of three-valued signals over a float scalar

`untilHalfOpen` with the strict until of [1, Sec. 4.2 (operators)], `KleeneSignal.untilFloat`; `&`,
`|` and the test `0 ∈ I` compare time stamps only, so a float `True` or `False` is the exact one
(`untilHalfOpenFloat_sound`).

## Inputs
* `lhs` – left signal
* `interval` – time interval
* `rhs` – right signal

## Output
* the until signal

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

/-- The half-open until with the strict until of `untilFloat`. -/
def KleeneSignal.untilHalfOpenFloat (lhs : KleeneSignal 𝕋) (interval : STLInterval 𝕋)
    (rhs : KleeneSignal 𝕋) : KleeneSignal 𝕋 :=
  -- 1. `lhs` at `t` and the strict until
  let later := KleeneSignal.and_ ![lhs, lhs.untilFloat interval rhs]
  -- 2. if `0 ∈ interval`, `rhs` at `t` itself
  if interval.containsZero then KleeneSignal.or_ ![later, rhs] else later

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

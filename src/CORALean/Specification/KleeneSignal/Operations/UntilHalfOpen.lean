module

public import CORALean.Specification.KleeneSignal.Operations.And
public import CORALean.Specification.KleeneSignal.Operations.Or
public import CORALean.Specification.KleeneSignal.Operations.Until
public import CORALean.Specification.STLInterval.Operations.ContainsZero

@[expose] public section

/-!
# The half-open until of three-valued signals

`phi U_I psi` holds at `t` if `psi` holds at some `t' ∈ t + I` and `phi` on `[t, t')`. It is the
strict until of [1, Sec. 4.2 (operators)] (`KleeneSignal.until`) with `phi` asked at `t` too, and
`psi` at `t` itself if `0 ∈ I`: `(phi & phi U_I psi) | psi`, the last part only if `0 ∈ I`. Kleene
`&` and `|` lose nothing. Real-only, a specification: it denotes the until over real time.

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


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The half-open until of `lhs` and `rhs` over `interval`. -/
noncomputable def KleeneSignal.untilHalfOpen (lhs : KleeneSignal ℝ) (interval : STLInterval ℝ)
    (rhs : KleeneSignal ℝ) : KleeneSignal ℝ :=
  -- 1. `lhs` at `t` and the strict until
  let later := KleeneSignal.and_ ![lhs, lhs.until interval rhs]
  -- 2. if `0 ∈ interval`, `rhs` at `t` itself
  if interval.containsZero then KleeneSignal.or_ ![later, rhs] else later

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

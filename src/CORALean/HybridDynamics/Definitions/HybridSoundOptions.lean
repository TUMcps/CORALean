module

public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.HybridDynamics.Definitions.GuardMethod

@[expose] public section

/-!
# `HybridSoundOptions`

The options of the reach queue over the sets of a hybrid automaton with linear flows, CORA's names
in brackets.

## Inputs
* `Δt` – step of every location (`timeStep`)
* `cert` – Lyapunov certificate `(P, L, a, σ)` of the flow matrix of every location, if any; checked
  where it is used, it bounds how the rounding errors grow
* `speed` – whether the curvature of a step is bounded from the speed `A x + u`
* `ρ` – order of the varying input's solution (`zonotopeOrder`)
* `tFinal` – final time
* `final` – locations whose entry is not followed (`finalLoc`)
* `method` – guard intersection (`guardIntersect`, `intervalMethod`)
* `basis` – bases of a crossing (`enclose`), from the location, the normal of the guard's first
  equality row and the sets
* `checkFlow` – whether a set that flows away from a guard is dropped (`intersectInvariant`'s test)
* `fuel` – number of queue entries at most

## Output
* the options
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of `HybridAutomaton.reachSoundFloat`. -/
structure HybridSoundOptions (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  Δt : L → 𝕋
  cert : L → Option (Mat 𝕋 n n × Mat 𝕋 n n × 𝕋 × 𝕋)
  speed : Bool
  ρ : ℕ
  tFinal : 𝕋
  final : L → Bool
  method : GuardMethod
  basis : L → Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)
  checkFlow : Bool
  fuel : ℕ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

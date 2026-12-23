module

public import CORALean.HybridDynamics.Definitions.GuardMethod
public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.Global.Tensor

@[expose] public section

/-!
# Options of the reach of an automaton with nonlinear flows

The options of the reach queue over the sets of a hybrid automaton whose flows are given by
expressions, CORA's names in brackets.

## Inputs
* `Δt` – step of every location (`timeStep`)
* `η` – Taylor terms of a linearized step (`taylorTerms`)
* `ρ` – order of the sets after a step (`zonotopeOrder`)
* `enlarge` – enlargement of the abstraction error in its loop, CORA's `1.1`
* `rounds` – number of rounds of a step's error loop at most
* `p` – tuning of the elementary functions of the flow
* `tFinal` – final time
* `final` – locations whose entry is not followed (`finalLoc`)
* `method` – guard intersection (`guardIntersect`, `intervalMethod`)
* `basis` – bases of a crossing (`enclose`), from the location, the normal of the guard's first
  equality row and the sets
* `fuel` – number of queue entries at most

## Output
* the options
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The options of `ExprAutomaton.reachSoundFloat`. -/
structure ExprSoundOptions (L 𝕋 : Type) [FloatOps 𝕋] (n : ℕ) where
  Δt : L → 𝕋
  η : ℕ
  ρ : ℕ
  enlarge : 𝕋
  rounds : ℕ
  p : ℕ
  tFinal : 𝕋
  final : L → Bool
  method : GuardMethod
  basis : L → Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)
  fuel : ℕ

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

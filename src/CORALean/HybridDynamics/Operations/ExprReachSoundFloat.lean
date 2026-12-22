module

public import CORALean.HybridDynamics.Operations.ExprLocationSoundVisitFloat
public import CORALean.HybridDynamics.Operations.SoundQueueFloat

@[expose] public section

/-!
# `ExprAutomaton.reachSoundFloat`

CORA's `hybridAutomaton/reach` with nonlinear flows, by conservative linearization with the error
loop, every bound rounded outward: the queue of `HybridAutomaton.reachSoundFloat`, each entry
worked off by the visit of its location (`ExprLocation.soundVisitFloat`). The branches hold every
time up to `tFinal`, the last step having the length of the rest.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach
* `tStart` – start time
* `ℓ₀` – initial location
* `X₀` – initial bundle

## Output
* the branches, each with its location, its parent and the sets with their times; none on failure
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The branches of the automaton from `X₀` in the location `ℓ₀` at the time `tStart`. -/
def ExprAutomaton.reachSoundFloat (HA : ExprAutomaton L 𝕋 n) (options : ExprSoundOptions L 𝕋 n)
    (tStart : 𝕋) (ℓ₀ : L) (X₀ : ZonoBundle (Vec 𝕋 n)) :
    Option (List (HybridSoundBranch L (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  soundQueueFloat (fun idx p => (HA.loc p.loc).soundVisitFloat options p.loc idx p) options.fuel
    [⟨ℓ₀, X₀, tStart, tStart, none⟩] []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

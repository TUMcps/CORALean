module

public import CORALean.HybridDynamics.HybridAutomaton
public import CORALean.HybridDynamics.Operations.LocationSoundVisitFloat
public import CORALean.HybridDynamics.Operations.SoundQueueFloat

@[expose] public section

/-!
# `HybridAutomaton.reachSoundFloat`

CORA's `hybridAutomaton/reach` with linear flows, over bundles, with every bound rounded outward: a
queue of entries, worked off in order, each by the visit of its location
(`Location.soundVisitFloat`), whose jumps join the end of the queue. In contrast to
`HybridAutomaton.reachQueueFloat`, the start sets are bundles, the last step has the length of the
rest, the steps are exact in the matrix exponential, and the branches hold every time up to
`tFinal`.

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
def HybridAutomaton.reachSoundFloat
    (HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (options : HybridSoundOptions L 𝕋 n) (tStart : 𝕋) (ℓ₀ : L) (X₀ : ZonoBundle (Vec 𝕋 n)) :
    Option (List (HybridSoundBranch L (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  soundQueueFloat (fun idx p => (HA.loc p.loc).soundVisitFloat options p.loc idx p) options.fuel
    [⟨ℓ₀, X₀, tStart, tStart, none⟩] []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

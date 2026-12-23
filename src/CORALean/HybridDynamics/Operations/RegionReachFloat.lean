module

public import CORALean.HybridDynamics.Operations.RegionLocationVisitFloat
public import CORALean.HybridDynamics.Operations.SoundQueueFloat

@[expose] public section

/-!
# `RegionAutomaton.reachFloat`

CORA's `hybridAutomaton/reach` with nonlinear flows over polynomial zonotopes, level sets as guards
and invariants, by conservative linearization or polynomialization with the error loop, every bound
rounded outward: the queue of `HybridAutomaton.reachSoundFloat`, each entry worked off by the visit
of its location (`RegionLocation.visitFloat`). The branches hold every time up to `tFinal`.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach
* `tStart` – start time
* `ℓ₀` – initial location
* `X₀` – initial set

## Output
* the branches, each with its location, its parent and the sets with their times; none on failure
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The branches of the automaton from `X₀` in the location `ℓ₀` at the time `tStart`. -/
def RegionAutomaton.reachFloat (HA : RegionAutomaton L 𝕋 n) (options : RegionOptions L 𝕋 n)
    (tStart : 𝕋) (ℓ₀ : L) (X₀ : PolyZonotope (Vec 𝕋 n)) :
    Option (List (HybridSoundBranch L (PolyZonotope (Vec 𝕋 n)) 𝕋)) :=
  soundQueueFloat (fun idx p => (HA.loc p.loc).visitFloat options p.loc idx p) options.fuel
    [⟨ℓ₀, X₀, tStart, tStart, none⟩] []

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

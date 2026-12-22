module

public import CORALean.HybridDynamics.Definitions.SoundQueue

@[expose] public section

/-!
# `soundQueueFloat`

The loop of CORA's `hybridAutomaton/reach`, for any flow, guard and set class: the entry at the
front of the queue is visited, its sets form a branch, numbered by those before it, and the entries
of its jumps join the end, until the queue is empty. `none` where a visit fails or `fuel` visits do
not empty the queue.

## Inputs
* `visit` – rule that visits an entry
* `fuel` – number of visits at most
* `q` – queue
* `acc` – branches so far

## Output
* the branches in the order of the visits, none on failure
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {L S 𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The branches after the queue `q` is worked off, after `acc`. -/
def soundQueueFloat (visit : HybridVisit L S 𝕋) (fuel : Nat) (q : List (HybridEntry L S 𝕋))
    (acc : List (HybridSoundBranch L S 𝕋)) : Option (List (HybridSoundBranch L S 𝕋)) :=
  match fuel, q with
  | _, [] => some acc                                               -- nothing left to visit
  | 0, _ :: _ => none                                               -- the fuel is spent
  | f + 1, p :: q => do
    let (ws, es) ← visit acc.length p                               -- the front of the queue
    soundQueueFloat visit f (q ++ es) (acc ++ [⟨p.loc, p.parent, ws⟩])  -- its jumps at the end

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

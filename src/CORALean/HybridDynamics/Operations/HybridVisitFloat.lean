module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.Float.Interfaces
public import CORALean.HybridDynamics.Definitions.FlowTube
public import CORALean.HybridDynamics.Definitions.SoundQueue
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# `hybridVisitFloat`

The visit of a location for any flow and any kind of set, CORA's `location/reach`: the windows of
the stay (`tube`) up to the rest of the time from the earliest entry on, the jumps from them
(`jumps`), and both in the time of the run, the times of the entry added to those within the stay.
An entry after the final time leaves nothing.

## Inputs
* `tube` – windows of a stay, from the horizon, the start set and the number of steps at most
* `jumps` – jumps from the start set and the windows, with the bounds of their times in the stay
* `tFinal` – final time
* `Δt` – step size of the location
* `idx` – number of the branch
* `p` – entry of the queue

## Output
* the windows of the stay and the entries of its jumps, none on failure
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {L S 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows and the jumps of the stay from the entry `p`. -/
def hybridVisitFloat (tube : 𝕋 → S → ℕ → Option (List (FlowWindow S 𝕋)))
    (jumps : S → List (FlowWindow S 𝕋) → Option (List (L × S × 𝕋 × 𝕋))) (tFinal Δt : 𝕋) (idx : ℕ)
    (p : HybridEntry L S 𝕋) : Option (List (HybridWindow S 𝕋) × List (HybridEntry L S 𝕋)) :=
  if ltStrict tFinal p.tlo then some ([], []) else                  -- after the final time
  -- 1. the stay, up to the rest of the time or out of the invariant
  let H := subUp tFinal p.tlo
  let steps := (⌈ToRat.toRat H / ToRat.toRat Δt⌉₊ + 2 : ℕ)
  match tube H p.set steps with
  | none => none
  | some ws =>
    -- 2. the jumps from its windows, both in the time of the run
    (jumps p.set ws).map fun js =>
      (ws.map fun w => ⟨w.set, addDown p.tlo w.startDown, addUp p.thi w.stopUp⟩,
        js.map fun j => ⟨j.1, j.2.1, addDown p.tlo j.2.2.1, addUp p.thi j.2.2.2, some idx⟩)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

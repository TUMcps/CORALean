module

public import CORALean.HybridDynamics.Operations.ReachSoundFloat
public import CORALean.HybridDynamics.Theorems.LocationSoundVisitFloatEnclosesStays
public import CORALean.HybridDynamics.Theorems.SoundQueueFloatOuter

@[expose] public section

/-!
# `HybridAutomaton.reachSoundFloat` holds every run

Every state of every run of the automaton up to `tFinal`, whatever its input, its disturbance and
the number of its jumps, is in a set of a branch of its location whose times hold the time of the
state: the visits are sound (`Location.soundVisitFloat_enclosesStays`), and the queue follows every
jump. A run ends at any of its states, so its end state stands for all of them. A jump exactly
at `tFinal` is such a run, followed by a stay of length `0`: its branch has a window at `tFinal`,
and the state after the jump has to be in the invariant of its location.
Runs into a final location are not followed; with `checkFlow` the stays before a jump are positive.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach
* `tStart` – start time
* `ℓ₀` – initial location
* `X₀` – initial bundle
* `T` – length of the run
* `ℓ` – location at its end
* `x` – state at its start
* `y` – state at its end

## Hypotheses
* `hx` – the run starts in `X₀`
* `hrun` – the run
* `hT` – the run ends by `tFinal`

## Conclusion
* the end state is in a set of a branch of `ℓ`, at a time of the set
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every run up to `tFinal` ends in a set of a branch, at a time of the set. -/
theorem HybridAutomaton.reachSoundFloat_outer
    (HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (options : HybridSoundOptions L 𝕋 n) (tStart : 𝕋) (ℓ₀ : L) (X₀ : ZonoBundle (Vec 𝕋 n)) {T : ℝ}
    {ℓ : L} {x y : Vec ℝ n} (hx : x ∈ X₀.toSet)
    (hrun : (HA.system options.final).IsRunAt options.checkFlow T ℓ₀ x ℓ y)
    (hT : toReal tStart + T ≤ toReal options.tFinal) : -- --- CONCL ---
    ∀ out ∈ HA.reachSoundFloat options tStart ℓ₀ X₀, ∃ b ∈ out, b.loc = ℓ ∧ ∃ w ∈ b.windows,
      y ∈ w.set.toSet ∧
        toReal tStart + T ∈ Set.Icc (toReal w.tlo) (toReal w.thi) := by -- --- PROOF ---
  intro out h
  exact ((HA.system options.final).soundQueueFloat_outer
    (Location.soundVisitFloat_enclosesStays HA options) options.fuel _ [] out h).2
    _ (List.mem_singleton_self _) _ ⟨le_rfl, le_rfl⟩ T ℓ x y hrun hx hT

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

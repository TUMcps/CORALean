module

public import CORALean.HybridDynamics.Operations.RegionReachFloat
public import CORALean.HybridDynamics.Theorems.RegionLocationVisitFloatEnclosesStays
public import CORALean.HybridDynamics.Theorems.SoundQueueFloatOuter

@[expose] public section

/-!
# `RegionAutomaton.reachFloat` holds every run of an automaton with level sets

The end of every run from the initial set that lasts until `tFinal` at most lies in a set of a
branch at the run's location, and the time of the end lies in the bounds of that set's times. The
runs are those of the automaton itself: any inputs in the input sets, any jump where a guard holds,
several at one instant included, and no step grid; with `checkFlow` those whose stays before a jump
have a positive length. The visits and the queue are sound
(`RegionLocation.visitFloat_enclosesStays`, `HybridSystem.soundQueueFloat_outer`). Not covered are
the runs that enter a final location. A jump exactly at `tFinal` is covered, as a run that ends with
a stay of length `0`: its branch has a window at `tFinal`.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach
* `tStart` – start time
* `ℓ₀` – initial location
* `X₀` – initial set
* `T` – length of the run
* `ℓ` – last location of the run
* `x` – first state of the run
* `y` – last state of the run

## Hypotheses
* `hx` – the run starts in the initial set
* `hrun` – it is a run of the automaton
* `hT` – it ends at `tFinal` or earlier

## Conclusion
* its last state is in a window of a branch at its last location, at the time it ends
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The branches hold every run from the initial set up to `tFinal`, at its time. -/
theorem RegionAutomaton.reachFloat_outer (HA : RegionAutomaton L 𝕋 n)
    (options : RegionOptions L 𝕋 n) (tStart : 𝕋) (ℓ₀ : L) (X₀ : PolyZonotope (Vec 𝕋 n)) {T : ℝ}
    {ℓ : L} {x y : Vec ℝ n} (hx : x ∈ X₀.toSet)
    (hrun : (HA.system options.final).IsRunAt options.checkFlow T ℓ₀ x ℓ y)
    (hT : toReal tStart + T ≤ toReal options.tFinal) : -- --- CONCL ---
    ∀ out ∈ HA.reachFloat options tStart ℓ₀ X₀, ∃ b ∈ out, b.loc = ℓ ∧ ∃ w ∈ b.windows,
      y ∈ w.set.toSet ∧
        toReal tStart + T ∈ Set.Icc (toReal w.tlo) (toReal w.thi) := by -- --- PROOF ---
  intro out h
  exact ((HA.system options.final).soundQueueFloat_outer
    (RegionLocation.visitFloat_enclosesStays HA options) options.fuel _ [] out h).2
    _ (List.mem_singleton_self _) _ ⟨le_rfl, le_rfl⟩ T ℓ x y hrun hx hT

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

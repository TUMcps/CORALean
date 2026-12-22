module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Operations.ExprAutomatonSystem
public import CORALean.HybridDynamics.Operations.ExprLocationSoundVisitFloat
public import CORALean.HybridDynamics.Theorems.GuardCrossingsFloatOuter
public import CORALean.HybridDynamics.Theorems.HybridVisitFloatEnclosesStays
public import CORALean.HybridDynamics.Theorems.NonlinearTubeFloatOuter

@[expose] public section

/-!
# `ExprLocation.soundVisitFloat` covers the stays of its location and their jumps

The stay is a flow of the location's nonlinear system, whose model the expressions give
(`dynModelFloat_encloses`), so the tube holds it (`Encloses.tubeFloat_outer`). A jump from its end
is one of the crossings, none of them pinned and none of their sets dropped, so jumps of stays of
the length `0` are covered too.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach

## Hypotheses
* none

## Conclusion
* the visits are sound for the runs that enter no final location
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.SoundFloatArithmetic

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- The visits of the locations are sound. -/
theorem ExprLocation.soundVisitFloat_enclosesStays (HA : ExprAutomaton L 𝕋 n)
    (options : ExprSoundOptions L 𝕋 n) : -- --- CONCL ---
    (HA.system options.final).EnclosesStays false options.tFinal
      fun idx p => (HA.loc p.loc).soundVisitFloat options p.loc idx p := by -- --- PROOF ---
  refine hybridVisitFloat_enclosesStays (S := ZonoBundle (Vec 𝕋 n)) _
    (Flow := fun l => (HA.loc l).sys.IsFlow (HA.loc l).U.toSet)
    (inv := fun l => (HA.loc l).inv.toSet)
    (tube := fun l => (NonlinearSys.dynModelFloat options.p n (HA.loc l).m (HA.loc l).f).tubeFloat
      (HA.loc l).U { Δt := options.Δt l, η := options.η, ρ := options.ρ } options.enlarge
      options.rounds fun R => IsDisjoint.isDisjoint (HA.loc l).inv R)
    (jumps := fun l => Location.guardCrossingsFloat (HA.loc l).trans options.final options.method
      (options.basis l) (fun _ _ _ _ _ => none) fun _ _ _ => true)
    (Δt := options.Δt) (fun l τ x h => h) ?_ ?_
  · intro l H X₀ fuel ws hws
    have h := NonlinearSys.dynModelFloat_encloses (𝕋 := 𝕋) (sys := (HA.loc l).sys)
      (f := (HA.loc l).f) (p := options.p) fun _ _ => rfl
    exact h.tubeFloat_outer (inv := (HA.loc l).inv.toSet)
      (fun R hR => IsDisjoint.isDisjoint_sound _ R hR) ws hws
  · -- a jump from the window of the stay's end
    rintro l H X₀ ws B hB τ x ⟨hflow, -⟩ - h₀ hτH - i hi hiB ℓ' y ⟨e, he, hg, rfl, hfin, rfl⟩
    exact Location.guardCrossingsFloat_outer hB.mono
      (fun j hj => ⟨(hB.times j hj).1, (hB.times j hj).2.2.2⟩) hi hiB hτH
      (hB.over i hi τ x hflow h₀ τ hiB le_rfl) he hfin hg
      (fun _ _ _ _ _ _ _ _ _ _ _ r hr => by simp at hr) fun _ _ _ _ _ => rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

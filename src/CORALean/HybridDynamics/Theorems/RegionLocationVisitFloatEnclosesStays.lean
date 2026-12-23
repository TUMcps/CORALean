module

public import CORALean.ContDynamics.NonlinearSys.Theorems.DynModelFloatEncloses
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.PolyZonotope.Float.Theorems.OfIndepOuter
public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Operations.RegionAutomatonSystem
public import CORALean.HybridDynamics.Operations.RegionLocationVisitFloat
public import CORALean.HybridDynamics.Theorems.GuardRegionCutFloatOuter
public import CORALean.HybridDynamics.Theorems.GuardRegionInwardFloatSound
public import CORALean.HybridDynamics.Theorems.GuardRegionMissFloatSound
public import CORALean.HybridDynamics.Theorems.HybridVisitFloatEnclosesStays
public import CORALean.HybridDynamics.Theorems.PolyTubeFloatOuter
public import CORALean.HybridDynamics.Theorems.SetCrossingsFloatOuter

@[expose] public section

/-!
# `RegionLocation.visitFloat` covers the stays of its location and their jumps

The stay is a flow of the location's nonlinear system, whose model the expressions give
(`dynModelFloat_encloses`), so the tube holds it (`Encloses.polyTubeFloat_outer`). A jump from its
end is one of the crossings (`setCrossingsFloat_outer`): the window is not certainly outside of the
guard, the cut keeps the state, and the image holds its reset.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach

## Hypotheses
* none

## Conclusion
* the visits are sound for the runs that enter no final location, with `checkFlow` for those whose
  stays before a jump have a positive length
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.SoundFloatArithmetic ContSetLike

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- The image of a set holds the resets of its states. -/
private theorem aux_image (e : Transition (GuardRegion 𝕋) L 𝕋 n) {S : PolyZonotope (Vec 𝕋 n)}
    {z : Vec ℝ n} (hz : z ∈ S.toSet) : e.reset z ∈ (RegionLocation.step_image e S).toSet :=
  Plus.plus_outer (S := PolyZonotope (Vec 𝕋 n)) _ _ (Set.add_mem_add
    (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒫𝒵[𝕋]) e.W S
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ hz)))
    (Zonotope.ofIndep_outer _ (Interval.zonotope_contains _
      (Interval.mem_point (α := Vec 𝕋 n) e.w))))


-- =======================================  MAIN THEOREM  ======================================= --

/-- The visits of the locations are sound. -/
theorem RegionLocation.visitFloat_enclosesStays (HA : RegionAutomaton L 𝕋 n)
    (options : RegionOptions L 𝕋 n) : -- --- CONCL ---
    (HA.system options.final).EnclosesStays options.checkFlow options.tFinal
      fun idx p => (HA.loc p.loc).visitFloat options p.loc idx p := by -- --- PROOF ---
  refine hybridVisitFloat_enclosesStays (S := PolyZonotope (Vec 𝕋 n)) _
    (Flow := fun l => (HA.loc l).sys.IsFlow (HA.loc l).U.toSet)
    (inv := fun l => (HA.loc l).inv.toSet)
    (tube := fun l => (NonlinearSys.dynModelFloat options.p n (HA.loc l).m
      (HA.loc l).f).polyTubeFloat (HA.loc l).U
        { Δt := options.Δt l, η := options.η, ρ := options.ρ } options.step options.enlarge
        options.rounds options.order
        (GuardRegion.missFloat options.p options.k options.roots 0 (HA.loc l).inv))
    (jumps := fun l _ ws => setCrossingsFloat (HA.loc l).trans options.final
      ((HA.loc l).step_noJump options)
      (GuardRegion.cutFloat options.p options.k options.roots options.tol options.order
        options.method (options.basis l)) RegionLocation.step_image ws)
    (Δt := options.Δt) (fun l τ x h => h) ?_ ?_
  · intro l H X₀ fuel ws hws
    have h := NonlinearSys.dynModelFloat_encloses (𝕋 := 𝕋) (sys := (HA.loc l).sys)
      (f := (HA.loc l).f) (p := options.p) fun _ _ => rfl
    exact h.polyTubeFloat_outer (inv := (HA.loc l).inv.toSet)
      (fun R hR => GuardRegion.missFloat_sound hR) ws hws
  · -- a jump from the window of the stay's end
    rintro l H X₀ ws B hB τ x ⟨hflow, hinv⟩ - h₀ hτH hdw i hi hiB ℓ' y ⟨e, he, hg, rfl, hfin, rfl⟩
    exact setCrossingsFloat_outer (den := GuardRegion.toSet)
      (fun R hz hzg => by
        rw [RegionLocation.step_noJump, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
        refine ⟨Bool.eq_false_iff.2 fun hR =>
          Set.disjoint_left.mp (GuardRegion.missFloat_sound hR) hz hzg, ?_⟩
        cases hc : options.checkFlow
        · exact Or.inl rfl
        · exact Or.inr (GuardRegion.inwardFloat_sound (sys := (HA.loc l).sys) (fun _ _ => rfl) hflow
            (hdw hc) hinv hz hzg))
      (fun g R₀ Rs R hR hz hzg => GuardRegion.cutFloat_outer hR hz hzg)
      (fun e R hz => aux_image e hz) hB.mono
      (fun j hj => ⟨(hB.times j hj).1, (hB.times j hj).2.2.2⟩) hi hiB hτH
      (hB.over i hi τ x hflow h₀ τ hiB le_rfl) he hfin hg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

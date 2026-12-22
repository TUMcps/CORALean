module

public import CORALean.HybridDynamics.Operations.HybridAutomatonSystem
public import CORALean.HybridDynamics.Definitions.EnclosesStays
public import CORALean.HybridDynamics.Operations.LocationSoundVisitFloat
public import CORALean.HybridDynamics.Theorems.Basic
public import CORALean.HybridDynamics.Theorems.GuardCrossingsFloatOuter
public import CORALean.HybridDynamics.Theorems.HybridVisitFloatEnclosesStays
public import CORALean.HybridDynamics.Theorems.LinearEmbedding
public import CORALean.HybridDynamics.Theorems.LinearTubeFloatOuter
public import CORALean.HybridDynamics.Theorems.LocationGuardOrientFloatSound
public import CORALean.HybridDynamics.Theorems.LocationMemCheckFlowFloatOfJump
public import CORALean.HybridDynamics.Theorems.PinCrossingFloatOuter

@[expose] public section

/-!
# `Location.soundVisitFloat` covers the stays of its location and their jumps

The stay is a flow of the location's linear system with the input `B u + c + E w`, which the tube
holds (`hybridVisitFloat_enclosesStays`). A jump from its end is one of the crossings: a pinned one
by the speed of the flow, and a set that is dropped cannot hold a state from which a positive stay
leaves the invariant's side of the guard.

## Inputs
* `HA` – hybrid automaton
* `options` – options of the reach

## Hypotheses
* none

## Conclusion
* the visits are sound for the runs that enter no final location, with positive stays before the
  jumps if `checkFlow` is on
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic ContSetLike Matrix

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [ToRat 𝕋] in
/-- A bundle with the end of a positive stay on the hyperplane is kept. -/
private theorem aux_keep (ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n) {τ : ℝ}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ ℓ.dynamics.m} {w : ℝ → Vec ℝ ℓ.dynamics.r}
    (traj : ℓ.IsTrajectory τ x u w) (hτ : 0 < τ) {nv : Vec 𝕋 n} {γ : 𝕋}
    (hγ : x τ ⬝ᵥ toRealVec nv = toReal γ) {R : ZonoBundle (Vec 𝕋 n)}
    (hR : x τ ∈ R.toSet) : -- --- CONCL ---
    ℓ.step_visitKeep nv γ R = true := by -- --- PROOF ---
  unfold Location.step_visitKeep
  split
  · rfl
  · rename_i c d hcd
    obtain ⟨hinv, hon⟩ := ℓ.guardOrientFloat?_sound nv γ (c, d) hcd
    refine List.all_eq_true.mpr fun Z hZ => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ
    have := ℓ.mem_checkFlowFloat_of_jump c d [R.Z i] (List.mem_singleton_self _) traj hτ hinv
      (SetIntersection.mem_toSet_ofFn.mp hR i) (hon _ hγ)
    simp [List.ne_nil_of_mem this]


omit [ToRat 𝕋] in
/-- A stay of a location is a flow of its linear system under the location's input set. -/
private theorem aux_isFlow (ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n) {τ : ℝ}
    {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ ℓ.dynamics.m} {w : ℝ → Vec ℝ ℓ.dynamics.r}
    (traj : ℓ.IsTrajectory τ x u w) : -- --- CONCL ---
    ℓ.dynamics.IsFlow ℓ.inputSetFloat.toSet τ x := by -- --- PROOF ---
  -- the same stay, over the sets themselves
  let ℓ' : Location ExactSet ExactSet L 𝕋 n := ⟨toSet ℓ.inv, ℓ.dynamics, toSet ℓ.U, toSet ℓ.W, []⟩
  have traj' : ℓ'.IsTrajectory τ x u w := ⟨traj.nonneg, traj.input, traj.dist, traj.meas,
    traj.integrable, traj.cont, traj.flow, traj.invariant⟩
  exact ⟨_, traj'.linearSys (R₀ := ({x 0} : Set (Vec ℝ n))) (U' := ℓ.inputSetFloat.toSet)
    (Set.mem_singleton _) traj.inputSetFloat_mem⟩

/-- The jumps of the operation from the windows of a tube hold every jump of a stay. -/
private theorem aux_jump (ℓ : Location 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    {options : HybridSoundOptions L 𝕋 n} {l : L} {Δt : 𝕋} {X₀ : ZonoBundle (Vec 𝕋 n)} {H : ℝ}
    {ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)} {B : ℕ → ℝ}
    (hB : IsFlowTubeAt (ℓ.dynamics.IsFlow ℓ.inputSetFloat.toSet) (toSet ℓ.inv) H X₀.toSet 0 ws B)
    {τ : ℝ} {x : ℝ → Vec ℝ n} {u : ℝ → Vec ℝ ℓ.dynamics.m} {w : ℝ → Vec ℝ ℓ.dynamics.r}
    (traj : ℓ.IsTrajectory τ x u w) (h₀ : x 0 ∈ X₀.toSet) (hτH : τ ≤ H)
    (hdw : options.checkFlow = true → 0 < τ) {i : ℕ} (hi : i < ws.length)
    (hiB : τ ∈ Set.Icc (B i) (B (i + 1)))
    {e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n} (he : e ∈ ℓ.trans)
    (hfin : options.final e.target = false) (hg : x τ ∈ e.guard.toSet) : -- --- CONCL ---
    ∀ js ∈ Location.guardCrossingsFloat ℓ.trans options.final options.method (options.basis l)
      (fun nv γ => Location.pinCrossingFloat ℓ.dynamics.A ℓ.inputSetFloat nv γ Δt)
      (fun nv γ R => !options.checkFlow || ℓ.step_visitKeep nv γ R) X₀ ws,
      ∃ j ∈ js, j.1 = e.target ∧ e.reset (x τ) ∈ j.2.1.toSet ∧
        τ ∈ Set.Icc (toReal j.2.2.1) (toReal j.2.2.2) := by -- --- PROOF ---
  have hflow := aux_isFlow ℓ traj
  refine Location.guardCrossingsFloat_outer hB.mono
    (fun j hj => ⟨(hB.times j hj).1, (hB.times j hj).2.2.2⟩) hi hiB hτH
    (hB.over i hi τ x hflow h₀ τ hiB le_rfl) he hfin hg ?_ ?_
  · -- a pinned crossing
    intro nv γ hγ j₀ P₀ w₀ wr hstart hj₀ hji hgrp r hr
    refine Location.pinCrossingFloat_outer ℓ.dynamics hB (P₀ := P₀) ?_ hj₀ hji hgrp hflow h₀
      traj.nonneg hiB hτH (by rw [dotProduct_comm]; exact hγ) r hr
    intro T x' hx' h₀' hT
    rcases hstart with ⟨rfl, rfl⟩ | ⟨w', hpos, hw', rfl⟩
    · rw [hB.start]; exact h₀'
    · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hw'
      have hsucc : j₀ - 1 + 1 = j₀ := by omega
      have := hB.stop (j₀ - 1) hlt T x' hx' h₀' (by rw [hsucc]; exact hT)
      rwa [hsucc] at this
  · -- a set with the end of the stay is kept
    intro nv γ hγ R hR
    cases hcf : options.checkFlow
    · rfl
    · simpa using aux_keep ℓ traj (hdw hcf) hγ hR


-- =======================================  MAIN THEOREM  ======================================= --

/-- The visits of the locations are sound. -/
theorem Location.soundVisitFloat_enclosesStays
    (HA : HybridAutomaton 𝒵[𝕋] (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    (options : HybridSoundOptions L 𝕋 n) : -- --- CONCL ---
    (HA.system options.final).EnclosesStays options.checkFlow options.tFinal
      fun idx p => (HA.loc p.loc).soundVisitFloat options p.loc idx p := by -- --- PROOF ---
  refine hybridVisitFloat_enclosesStays (S := ZonoBundle (Vec 𝕋 n)) _
    (Flow := fun l => (HA.loc l).dynamics.IsFlow (HA.loc l).inputSetFloat.toSet)
    (inv := fun l => (HA.loc l).inv.toSet)
    (tube := fun l => LinearSys.tubeFloat (HA.loc l).dynamics.A (HA.loc l).inputSetFloat
      (options.cert l) options.speed (fun R => IsDisjoint.isDisjoint (HA.loc l).inv R)
      (options.Δt l) options.ρ)
    (jumps := fun l => Location.guardCrossingsFloat (HA.loc l).trans options.final options.method
      (options.basis l)
      (fun nv γ => Location.pinCrossingFloat (HA.loc l).dynamics.A (HA.loc l).inputSetFloat nv γ
        (options.Δt l))
      fun nv γ R => !options.checkFlow || (HA.loc l).step_visitKeep nv γ R)
    (Δt := options.Δt) ?_ ?_ ?_
  · rintro l τ x ⟨u, w, traj⟩
    exact ⟨aux_isFlow _ traj, traj.invariant⟩
  · intro l H X₀ fuel ws hws
    exact LinearSys.tubeFloat_outer _ (inv := (HA.loc l).inv.toSet)
      (fun R hR => IsDisjoint.isDisjoint_sound _ R hR) ws hws
  · rintro l H X₀ ws B hB τ x ⟨u, w, traj⟩ - h₀ hτH hdw i hi hiB ℓ' y ⟨e, he, hg, rfl, hfin, rfl⟩
    exact aux_jump _ hB traj h₀ hτH hdw hi hiB he hfin hg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

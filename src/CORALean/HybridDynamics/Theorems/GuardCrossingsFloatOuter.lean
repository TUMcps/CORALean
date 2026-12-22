module

public import CORALean.ContSet.HPolytope.Float.Instances
public import CORALean.ContSet.HPolytope.Float.Theorems.HyperplaneSound
public import CORALean.HybridDynamics.Operations.GuardCrossingsFloat
public import CORALean.HybridDynamics.Theorems.GuardCutFloatOuter
public import CORALean.HybridDynamics.Theorems.GuardGroupsChain
public import CORALean.HybridDynamics.Theorems.GuardGroupsMem
public import CORALean.ContSet.ZonoBundle.Float.Theorems.OfListExact
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ToSetPoint

@[expose] public section

/-!
# `Location.guardCrossingsFloat` holds every jump out of a stay

A state `z` at the time `T` in the window `i` of a stay and in the guard of a transition: the window
is a hit, its crossing holds the steps from its first one `j₀` to `i`, and either the crossing is
pinned, and the pinned set and times hold `z` and `T`, or the window `i` is kept and is cut by the
guard. So one of the jumps leads to the target, holds the reset of `z` and its times hold `T`. What
`pin` and `keep` must satisfy is asked at this state only, so any flow may supply them.

## Inputs
* `trans` – transitions of the location
* `final` – locations that are not entered
* `method` – guard intersection
* `basis` – bases of a crossing
* `pin` – pinned set and times of a crossing
* `keep` – whether a set stays
* `X₀` – start set of the stay
* `ws` – windows of the stay
* `B` – times of the steps
* `H` – horizon
* `i` – number of the window of the state
* `T` – time of the jump
* `z` – state before the jump
* `e` – transition of the jump

## Hypotheses
* `hB` – the times of the steps grow
* `htimes` – the windows' bounds hold for the times of the steps, up to the horizon
* `hi` – there is a window of this number
* `hT` – the time lies in this step
* `hTH` – the time is at most the horizon
* `hz` – the state lies in the window
* `he` – the transition leaves the location
* `hfin` – its target is not final
* `hg` – the state lies in the guard
* `hpin` – a pinned crossing holds the state and the time
* `hkeep` – a set that holds the state is kept

## Conclusion
* one of the jumps holds the reset state and the time
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic ContSetLike Matrix

variable {n : ℕ} {L 𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A successful `mapM` in `Option` has an answer for every entry. -/
private theorem aux_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, _, a, ha => absurd ha (List.not_mem_nil)
  | a :: l, l', h, a', ha' => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨c, hc, hfc⟩ := aux_mapM_some hbs a' ha'
      exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩

/-- A chain of consecutive numbers holds every number up to one of its own. -/
private theorem aux_chain {a : ℕ} {l : List ℕ} (h : List.IsChain (fun a b => b = a + 1) (a :: l))
    {i : ℕ} (hi : i ∈ a :: l) {k : ℕ} (hak : a ≤ k) (hki : k ≤ i) : -- --- CONCL ---
    k ∈ a :: l := by -- --- PROOF ---
  induction l generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp hi
    exact List.mem_singleton.mpr (le_antisymm hki hak)
  | cons b l ih =>
    obtain ⟨rfl, hbl⟩ := List.isChain_cons_cons.mp h
    rcases Nat.eq_or_lt_of_le hak with rfl | hlt
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact List.mem_cons_of_mem _ (ih hbl hi hlt)

omit [ToRat 𝕋] in
/-- The latest end is after every end. -/
private theorem aux_latest {S : Type} (wr : List (FlowWindow S 𝕋)) (t : 𝕋) : -- --- CONCL ---
    toReal t ≤ toReal (wr.foldl (fun t w => maximum t w.stopUp) t) ∧
      ∀ w ∈ wr, toReal w.stopUp ≤
        toReal (wr.foldl (fun t w => maximum t w.stopUp) t) := by -- --- PROOF ---
  induction wr generalizing t with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons w wr ih =>
    obtain ⟨h1, h2⟩ := ih (maximum t w.stopUp)
    rw [toReal_maximum] at h1
    refine ⟨(le_max_left _ _).trans h1, fun w' hw' => ?_⟩
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact (le_max_right _ _).trans h1
    · exact h2 w' hw'

omit [ToRat 𝕋] in
/-- The reset of a state of the bundle lies in the image. -/
private theorem aux_reset (e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)
    {zB : ZonoBundle (Vec 𝕋 n)} {z : Vec ℝ n} (hz : z ∈ zB.toSet) : -- --- CONCL ---
    e.reset z ∈ (Location.step_crossingReset e zB).toSet := by -- --- PROOF ---
  refine (ZonoBundle.mem_ofList_iff _).mpr fun Z hZ => ?_
  obtain ⟨Z', hZ', rfl⟩ := List.mem_map.mp hZ
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ'
  refine Zonotope.plus_outer _ _ (Set.add_mem_add
    (Mtimes.mtimes_outer (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) e.W (zB.Z i)
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ (SetIntersection.mem_toSet_ofFn.mp hz i)))) ?_)
  rw [Zonotope.toSet_point]
  exact Set.mem_singleton _


-- =======================================  MAIN THEOREM  ======================================= --

/-- A jump from a state of the stay, at the time `T`, is in one of the jumps of the operation. -/
theorem Location.guardCrossingsFloat_outer
    {trans : List (Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n)} {final : L → Bool}
    {method : GuardMethod}
    {basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n)}
    {pin : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋 →
      List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) → Option (ZonoBundle (Vec 𝕋 n) × 𝕋 × 𝕋)}
    {keep : Vec 𝕋 n → 𝕋 → ZonoBundle (Vec 𝕋 n) → Bool} {X₀ : ZonoBundle (Vec 𝕋 n)}
    {ws : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)} {B : ℕ → ℝ} (hB : Monotone B) {H : ℝ}
    (htimes : ∀ (j : ℕ) (hj : j < ws.length), toReal ws[j].startDown ≤ B j ∧
      ∀ t ≤ B (j + 1), t ≤ H → t ≤ toReal ws[j].stopUp) {i : ℕ} (hi : i < ws.length) {T : ℝ}
    (hT : T ∈ Set.Icc (B i) (B (i + 1))) (hTH : T ≤ H) {z : Vec ℝ n}
    (hz : z ∈ ws[i].set.toSet) {e : Transition (fun k => HPolytope 𝕋 (Vec 𝕋 k)) L 𝕋 n}
    (he : e ∈ trans) (hfin : final e.target = false) (hg : z ∈ e.guard.toSet)
    (hpin : ∀ nv γ, z ⬝ᵥ toRealVec nv = toReal γ → ∀ (j₀ : ℕ) (P₀ : ZonoBundle (Vec 𝕋 n))
      (w₀ : FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋) (wr : List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)),
      ((j₀ = 0 ∧ P₀ = X₀) ∨ ∃ w, 0 < j₀ ∧ ws[j₀ - 1]? = some w ∧ P₀ = w.stop) →
      ws[j₀]? = some w₀ → j₀ ≤ i → (∀ k, j₀ ≤ k → k ≤ i → ∃ w ∈ w₀ :: wr, ws[k]? = some w) →
      ∀ r ∈ pin nv γ P₀ w₀ wr, z ∈ r.1.toSet ∧ T ∈ Set.Icc (toReal r.2.1) (toReal r.2.2))
    (hkeep : ∀ nv γ, z ⬝ᵥ toRealVec nv = toReal γ → ∀ R : ZonoBundle (Vec 𝕋 n), z ∈ R.toSet →
      keep nv γ R = true) : -- --- CONCL ---
    ∀ js ∈ Location.guardCrossingsFloat trans final method basis pin keep X₀ ws,
      ∃ j ∈ js, j.1 = e.target ∧ e.reset z ∈ j.2.1.toSet ∧
        T ∈ Set.Icc (toReal j.2.2.1) (toReal j.2.2.2) := by -- --- PROOF ---
  intro js h
  rw [Option.mem_def, Location.guardCrossingsFloat] at h
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp h
  -- the window is a hit of the guard
  obtain ⟨g, hglt, hge⟩ := List.mem_iff_getElem.mp he
  have hhit : (g, i) ∈ Location.step_crossingHits trans final ws := by
    have hnd : IsDisjoint.isDisjoint e.guard ws[i].set = false := by
      cases hd : IsDisjoint.isDisjoint e.guard ws[i].set
      · rfl
      · exact absurd hg (Set.disjoint_left.mp (IsDisjoint.isDisjoint_sound _ _ hd) hz)
    unfold Location.step_crossingHits
    refine List.mem_flatMap.mpr ⟨(e, g), List.mem_zipIdx_iff_getElem?.mpr
      (by simp [List.getElem?_eq_getElem hglt, hge]), ?_⟩
    simp only [hfin, Bool.false_eq_true, if_false]
    exact List.mem_filterMap.mpr ⟨(ws[i], i), List.mem_zipIdx_iff_getElem?.mpr
      (by simp [List.getElem?_eq_getElem hi]), by simp [hnd]⟩
  -- in a crossing of consecutive steps from `j₀` on
  obtain ⟨j₀, js', hgrp, hj₀, himem⟩ := Location.guardGroups_mem _ hhit
  have hchain := Location.guardGroups_chain _ _ hgrp
  obtain ⟨o, ho, hfo⟩ := aux_mapM_some hout _ hgrp
  -- its windows
  have hj₀lt : j₀ < ws.length := lt_of_le_of_lt hj₀ hi
  have hsel : (j₀ :: js').filterMap (fun j => ws[j]?) =
      ws[j₀] :: js'.filterMap (fun j => ws[j]?) := by
    rw [List.filterMap_cons_some (List.getElem?_eq_getElem hj₀lt)]
  set wr := js'.filterMap (fun j => ws[j]?) with hwr
  have hall : ∀ k, j₀ ≤ k → k ≤ i → ∃ w ∈ ws[j₀] :: wr, ws[k]? = some w := by
    intro k h1 h2
    have hklt : k < ws.length := lt_of_le_of_lt h2 hi
    refine ⟨ws[k], ?_, List.getElem?_eq_getElem hklt⟩
    rw [← hsel]
    exact List.mem_filterMap.mpr ⟨k, aux_chain hchain himem h1 h2, List.getElem?_eq_getElem hklt⟩
  obtain ⟨wi, hwi, hwi'⟩ := hall i hj₀ le_rfl
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hwi'
  subst hwi'
  -- the times of the crossing hold `T`
  have hlo : toReal ws[j₀].startDown ≤ T := (htimes j₀ hj₀lt).1.trans ((hB hj₀).trans hT.1)
  have hhi : T ≤ toReal (wr.foldl (fun t w => maximum t w.stopUp) ws[j₀].stopUp) := by
    obtain ⟨h1, h2⟩ := aux_latest wr ws[j₀].stopUp
    have := (htimes i hi).2 T hT.2 hTH
    rcases List.mem_cons.mp hwi with h3 | h3
    · rw [h3] at this; exact this.trans h1
    · exact this.trans (h2 _ h3)
  -- a set that is cut holds the state, and the time bounds hold
  have hsets : ∃ s, s = Location.step_crossingSets pin keep e.guard.hyperplane?
        (Location.step_crossingStart X₀ ws j₀) ws[j₀] wr ∧
      (∃ R ∈ s.1, z ∈ R.toSet) ∧ T ∈ Set.Icc (toReal s.2.1) (toReal s.2.2) := by
    refine ⟨_, rfl, ?_⟩
    have hzall : ws[i].set ∈ (ws[j₀] :: wr).map FlowWindow.set := List.mem_map_of_mem hwi
    unfold Location.step_crossingSets
    dsimp only
    split
    · exact ⟨⟨_, hzall, hz⟩, hlo, hhi⟩
    · -- a bare hyperplane: the state is on it
      rename_i nv γ hhp
      have hγ := HPolytope.dotProduct_of_hyperplane _ hg (nv, γ) hhp
      -- the set of the state is kept
      have hmem := List.mem_filter.mpr ⟨hzall, hkeep nv γ hγ _ hz⟩
      split
      · rename_i hnil
        rw [hnil] at hmem
        simp at hmem
      split
      · -- pinned: the set at the start is that of the step before
        rename_i P lo hi' hP
        have hstart : (j₀ = 0 ∧ Location.step_crossingStart X₀ ws j₀ = X₀) ∨
            ∃ w, 0 < j₀ ∧ ws[j₀ - 1]? = some w ∧
              Location.step_crossingStart X₀ ws j₀ = w.stop := by
          rcases j₀ with _ | j
          · exact Or.inl ⟨rfl, rfl⟩
          · have hj : j < ws.length := by omega
            refine Or.inr ⟨ws[j], by omega, by simp [List.getElem?_eq_getElem hj], ?_⟩
            simp [Location.step_crossingStart, List.getElem?_eq_getElem hj]
        obtain ⟨h1, h2⟩ := hpin nv γ hγ j₀ _ _ wr hstart (List.getElem?_eq_getElem hj₀lt) hj₀ hall
          _ hP
        exact ⟨⟨P, List.mem_singleton_self _, h1⟩, h2⟩
      · exact ⟨⟨_, hmem, hz⟩, hlo, hhi⟩
  -- the jump of the crossing
  unfold Location.step_crossingJump at hfo
  rw [hsel, List.getElem?_eq_getElem hglt, hge] at hfo
  obtain ⟨s, hsdef, ⟨R, hR, hzR⟩, htime⟩ := hsets
  simp only [← hsdef] at hfo
  split at hfo
  · rename_i hnil; rw [hnil] at hR; simp at hR
  rename_i R₀ Rs hs
  rw [hs] at hR
  split at hfo
  · simp at hfo
  · -- a cut with a state is not certainly empty
    rename_i hcut
    obtain ⟨zB, hzB, -⟩ := Location.guardCutFloat_outer method _ R₀ Rs e.guard hR hzR hg _ hcut
    simp at hzB
  · rename_i zB hcut
    obtain ⟨zB', hzB, hz'⟩ := Location.guardCutFloat_outer method _ R₀ Rs e.guard hR hzR hg _ hcut
    cases hzB
    simp only [Option.some.injEq] at hfo
    subst hfo
    exact ⟨_, List.mem_filterMap.mpr ⟨_, ho, rfl⟩, rfl, aux_reset e hz', htime⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

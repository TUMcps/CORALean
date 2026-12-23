module

public import CORALean.HybridDynamics.Operations.Basic
public import CORALean.HybridDynamics.Operations.SetCrossingsFloat
public import CORALean.HybridDynamics.Theorems.GuardGroupsChain
public import CORALean.HybridDynamics.Theorems.GuardGroupsMem

@[expose] public section

/-!
# `setCrossingsFloat` holds every jump out of a stay

A state `z` at the time `T` in the window `i` of a stay and in the guard of a transition: the window
is a hit, its crossing holds the steps from its first one to `i`, and is cut by the guard. So one of
the jumps leads to the target, holds the reset of `z`, and its times hold `T`.

## Inputs
* `trans` – transitions of the location
* `final` – locations that are not entered
* `miss` – whether a set is certainly outside of a guard
* `cut` – the part of the sets of a crossing in a guard
* `image` – image of a set under the reset
* `den` – set that a guard stands for
* `ws` – windows of the stay
* `B` – times of the steps
* `H` – horizon
* `i` – number of the window of the state
* `T` – time of the jump
* `z` – state before the jump
* `e` – transition of the jump

## Hypotheses
* `hmiss` – a set outside of a guard has no state in it
* `hcut` – a cut holds the states of the sets in the guard
* `himage` – the image holds the resets
* `hB` – the times of the steps grow
* `htimes` – the windows' bounds hold for the times of the steps, up to the horizon
* `hi` – there is a window of this number
* `hT` – the time lies in this step
* `hTH` – the time is at most the horizon
* `hz` – the state lies in the window
* `he` – the transition leaves the location
* `hfin` – its target is not final
* `hg` – the state lies in the guard

## Conclusion
* one of the jumps holds the reset state and the time
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps CORALean.Float.SoundFloatArithmetic ContSetLike

variable {n : ℕ} {L S 𝕋 : Type} {G : ℕ → Type} [ContSetLike S (Vec ℝ n)] [FloatOps 𝕋]
  [SoundFloatArithmetic 𝕋]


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


-- =======================================  MAIN THEOREM  ======================================= --

/-- A jump from a state of the stay, at the time `T`, is in one of the jumps of the operation. -/
theorem setCrossingsFloat_outer {trans : List (Transition G L 𝕋 n)} {final : L → Bool}
    {miss : G n → S → Bool} {cut : G n → S → List S → Option (Option S)}
    {image : Transition G L 𝕋 n → S → S} {den : G n → Set (Vec ℝ n)}
    {ws : List (FlowWindow S 𝕋)} {B : ℕ → ℝ} {H : ℝ} {i : ℕ} {T : ℝ} {z : Vec ℝ n}
    {e : Transition G L 𝕋 n} (hmiss : ∀ g R, miss g R = true → Disjoint (toSet R) (den g))
    (hcut : ∀ g R₀ Rs, ∀ R ∈ R₀ :: Rs, z ∈ toSet R → z ∈ den g → ∀ r ∈ cut g R₀ Rs,
      ∃ R', r = some R' ∧ z ∈ toSet R')
    (himage : ∀ e R, z ∈ toSet R → e.reset z ∈ toSet (image e R)) (hB : Monotone B)
    (htimes : ∀ (j : ℕ) (hj : j < ws.length), toReal ws[j].startDown ≤ B j ∧
      ∀ t ≤ B (j + 1), t ≤ H → t ≤ toReal ws[j].stopUp) (hi : i < ws.length)
    (hT : T ∈ Set.Icc (B i) (B (i + 1))) (hTH : T ≤ H) (hz : z ∈ toSet ws[i].set) (he : e ∈ trans)
    (hfin : final e.target = false) (hg : z ∈ den e.guard) : -- --- CONCL ---
    ∀ js ∈ setCrossingsFloat trans final miss cut image ws,
      ∃ j ∈ js, j.1 = e.target ∧ e.reset z ∈ toSet j.2.1 ∧
        T ∈ Set.Icc (toReal j.2.2.1) (toReal j.2.2.2) := by -- --- PROOF ---
  intro js h
  rw [Option.mem_def, setCrossingsFloat] at h
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp h
  -- the window is a hit of the guard
  obtain ⟨g, hglt, hge⟩ := List.mem_iff_getElem.mp he
  have hhit : (g, i) ∈ step_setHits trans final miss ws := by
    have hnd : miss e.guard ws[i].set = false := by
      cases hd : miss e.guard ws[i].set
      · rfl
      · exact absurd hg (Set.disjoint_left.mp (hmiss _ _ hd) hz)
    unfold step_setHits
    refine List.mem_flatMap.mpr ⟨(e, g), List.mem_zipIdx_iff_getElem?.mpr
      (by simp [List.getElem?_eq_getElem hglt, hge]), ?_⟩
    simp only [hfin, Bool.false_eq_true, if_false]
    exact List.mem_filterMap.mpr ⟨(ws[i], i), List.mem_zipIdx_iff_getElem?.mpr
      (by simp [List.getElem?_eq_getElem hi]), by simp [hnd]⟩
  -- in a crossing of consecutive steps from `j₀` on
  obtain ⟨j₀, js', hgrp, hj₀, himem⟩ := Location.guardGroups_mem _ hhit
  obtain ⟨o, ho, hfo⟩ := aux_mapM_some hout _ hgrp
  have hj₀lt : j₀ < ws.length := lt_of_le_of_lt hj₀ hi
  have hsel : (j₀ :: js').filterMap (fun j => ws[j]?) =
      ws[j₀] :: js'.filterMap (fun j => ws[j]?) := by
    rw [List.filterMap_cons_some (List.getElem?_eq_getElem hj₀lt)]
  set wr := js'.filterMap (fun j => ws[j]?) with hwr
  have hwi : ws[i] ∈ ws[j₀] :: wr := by
    rw [← hsel]
    exact List.mem_filterMap.mpr ⟨i, himem, List.getElem?_eq_getElem hi⟩
  -- the times of the crossing hold `T`
  have hlo : toReal ws[j₀].startDown ≤ T := (htimes j₀ hj₀lt).1.trans ((hB hj₀).trans hT.1)
  have hhi : T ≤ toReal (wr.foldl (fun t w => maximum t w.stopUp) ws[j₀].stopUp) := by
    obtain ⟨h1, h2⟩ := aux_latest wr ws[j₀].stopUp
    have := (htimes i hi).2 T hT.2 hTH
    rcases List.mem_cons.mp hwi with h3 | h3
    · rw [h3] at this; exact this.trans h1
    · exact this.trans (h2 _ h3)
  -- the jump of the crossing: its cut holds the state
  unfold step_setJump at hfo
  rw [hsel, List.getElem?_eq_getElem hglt, hge] at hfo
  have hcut' := hcut e.guard ws[j₀].set (wr.map FlowWindow.set) ws[i].set
    (by rw [← List.map_cons]; exact List.mem_map_of_mem hwi) hz hg
  split at hfo
  · rename_i e' w₀ wr' h1 h2
    cases h1
    cases h2
    split at hfo
    · exact absurd hfo (by simp)
    · rename_i hc
      obtain ⟨R', hR', -⟩ := hcut' _ hc
      simp at hR'
    · -- the cut, and its image under the reset
      rename_i R hc
      obtain ⟨R', hR', hzR⟩ := hcut' _ hc
      cases hR'
      simp only [Option.some.injEq] at hfo
      subst hfo
      exact ⟨_, List.mem_filterMap.mpr ⟨_, ho, rfl⟩, rfl, himage e _ hzR, hlo, hhi⟩
  · rename_i hno
    exact (hno _ _ _ rfl rfl).elim

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

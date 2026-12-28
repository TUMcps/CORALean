module

public import CORALean.ContSet.HPolytope.Float.Theorems.IntersectionExact
public import CORALean.ContSet.HPolytope.Float.Theorems.LiftExact
public import CORALean.HybridDynamics.Parallel.Operations.SlotValue
public import CORALean.HybridDynamics.Parallel.Operations.MergeTransitionSetsCora
public import CORALean.HybridDynamics.Theorems.LinearResetLiftBind
public import CORALean.HybridDynamics.Theorems.LinearResetLiftInputBind
public import CORALean.HybridDynamics.Theorems.LinearResetLiftOfNotMem
public import CORALean.HybridDynamics.Theorems.LinearResetResolveCoraApply
public import CORALean.HybridDynamics.Theorems.LinearResetSynchronizeCoraApply

@[expose] public section

/-!
# A merged transition is the transitions of its participants, read at their states

At the reals, where no operation rounds, every transition that `mergeTransitionSetsCora` returns
belongs to a list of participants `(component, transition)`, one per jumping component. Its guard
holds exactly at the joint states whose bound states lie in every participant's guard. Its reset
gives at a participant's states the participant's reset, each input replaced by the value of its
slot, and leaves the states of every other component as they are.

## Inputs
* `comps` – components in their locations
* `out` – merged transitions
* `joint` – one of them

## Hypotheses
* `hbind` – no two states of the components are bound to the same joint state
* `herr` – the guards carry no error
* `h` – the merge succeeds
* `hj` – `joint` is one of the merged transitions

## Conclusion
* guard and reset of `joint` are those of its participants, read at the bound states
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps Matrix

variable {N : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A successful `mapM` pairs the entries with their results. -/
private theorem ParallelHybridAutomaton.aux_mapM_forall₂ {α β : Type}
    (g : α → Except String β) (l : List α) {r : List β} (h : l.mapM g = .ok r) : -- --- CONCL ---
     List.Forall₂ (fun a b => g a = .ok b) l r := by -- --- PROOF ---
  induction l generalizing r with
  | nil =>
    obtain rfl := Except.ok.inj h
    exact .nil
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases ha : g a with
    | error e => rw [ha] at h; cases h
    | ok y =>
      cases hl : l.mapM g with
      | error e => rw [ha, hl] at h; cases h
      | ok ys =>
        rw [ha, hl] at h
        obtain rfl := Except.ok.inj h
        exact .cons ha (ih hl)

/-- The participants of a combination are one of each list, so their components are those of the
lists. -/
private theorem ParallelHybridAutomaton.aux_combinations_fst {ι : Type} (l : List ι)
    (key : ι → ℕ) (f : ι → List (ℕ × ℕ)) (hf : ∀ i ∈ l, ∀ p ∈ f i, p.1 = key i) : -- --- CONCL ---
     ∀ r ∈ ParallelHybridAutomaton.step_combinationsCora (l.map f), r.map Prod.fst = l.map
         key := by -- --- PROOF ---
  induction l with
  | nil =>
    intro r hr
    simp only [List.map_nil, ParallelHybridAutomaton.step_combinationsCora,
      List.mem_singleton] at hr
    simp [hr]
  | cons a l ih =>
    intro r hr
    simp only [List.map_cons, ParallelHybridAutomaton.step_combinationsCora, List.mem_flatMap,
      List.mem_map] at hr
    obtain ⟨rest, hrest, p, hp, rfl⟩ := hr
    rw [List.map_cons, List.map_cons, hf a (List.mem_cons_self ..) p hp,
      ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) rest hrest]

/-- No component takes part twice in a jump. -/
private theorem ParallelHybridAutomaton.aux_participants_nodup
    (comps : List (ParallelHybridAutomaton.ComponentCora ℝ N)) : -- --- CONCL ---
     ∀ parts ∈ ParallelHybridAutomaton.step_participantsCora comps, (parts.map
         Prod.fst).Nodup := by -- --- PROOF ---
  intro parts h
  unfold ParallelHybridAutomaton.step_participantsCora at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨⟨comp, i⟩, _, hi⟩ := List.mem_flatMap.1 h
    obtain ⟨⟨_, j⟩, _, rfl⟩ := List.mem_map.1 hi
    simp
  · obtain ⟨label, _, hl⟩ := List.mem_flatMap.1 h
    dsimp only at hl
    split at hl
    · cases hl
    · have key := ParallelHybridAutomaton.aux_combinations_fst
        (comps.zipIdx.filter (·.1.labels.contains label)) Prod.snd
        (fun c => (c.1.trans.zipIdx.filter (·.1.label = label)).map fun t => (c.2, t.2))
        (fun c _ p hp => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
          rfl) parts hl
      rw [key]
      refine (List.filter_sublist.map Prod.snd).nodup ?_
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'

/-- The slots of component `i` stand behind those of the components before it. -/
private theorem ParallelHybridAutomaton.aux_slot
    (comps : List (ParallelHybridAutomaton.ComponentCora ℝ N)) (i o : ℕ)
    (comp : ParallelHybridAutomaton.ComponentCora ℝ N) (h : comps[i]? = some comp) (l : ℕ)
    (hl : l < comp.binds.length) : -- --- CONCL ---
     ∃ first, (comps.scanl (fun o c => o + c.binds.length) o).getD i 0 = o + first ∧
      (comps.flatMap (·.binds))[first + l]? = comp.binds[l]? := by -- --- PROOF ---
  induction comps generalizing i o with
  | nil => simp at h
  | cons c cs ih =>
    cases i with
    | zero =>
      obtain rfl : c = comp := by simpa using h
      refine ⟨0, by cases cs <;> simp [List.scanl_cons, List.scanl_nil], ?_⟩
      rw [List.flatMap_cons, Nat.zero_add, List.getElem?_append_left hl]
    | succ i =>
      obtain ⟨first, h₁, h₂⟩ := ih i (o + c.binds.length) (by simpa using h)
      refine ⟨c.binds.length + first, ?_, ?_⟩
      · rw [List.scanl_cons, List.getD_cons_succ, h₁, Nat.add_assoc]
      · rw [List.flatMap_cons, Nat.add_assoc, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, h₂]

/-- Over the reals a vector passes the zero test iff it is zero. -/
private theorem ParallelHybridAutomaton.aux_isZeroVec {n : ℕ} (v : Vec ℝ n) : -- --- CONCL ---
     HPolytope.isZeroVec v = true ↔ ∀ j, v j = 0 := by -- --- PROOF ---
  have e : ∀ a : ℝ, HPolytope.eqScalar a (zero : ℝ) = true ↔ a = 0 := fun a => by
    change (decide (a ≤ 0) && decide ((0 : ℝ) ≤ a)) = true ↔ a = 0
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, le_antisymm_iff]
  simp only [HPolytope.isZeroVec, List.all_eq_true, List.mem_finRange, forall_const]
  exact forall_congr' fun j => e (v j)

/-- A lifted guard carries no error if the guard carries none. -/
private theorem ParallelHybridAutomaton.aux_lift_errFree {n : ℕ} (P : HPolytope ℝ (Vec ℝ n))
    (dims : Fin n → Fin N) (h : P.isErrFree = true) : -- --- CONCL ---
    (P.lift_ dims).isErrFree = true := by -- --- PROOF ---
  simp only [HPolytope.isErrFree, Bool.and_eq_true,
    ParallelHybridAutomaton.aux_isZeroVec] at h ⊢
  have col : ∀ v : Vec ℝ n, (∀ j, v j = 0) →
      ∀ j, HPolytope.liftCols dims (fun _ : Fin 1 => v) 0 j = 0 := by
    intro v hv j
    unfold HPolytope.liftCols
    split
    · exact hv _
    · rfl
  exact ⟨⟨col _ h.1.1, col _ h.1.2⟩, h.2⟩

/-- Two polytopes without error stacked carry none. -/
private theorem ParallelHybridAutomaton.aux_inter_errFree {n : ℕ} (P Q : HPolytope ℝ (Vec ℝ n))
    (hP : P.isErrFree = true) (hQ : Q.isErrFree = true) : -- --- CONCL ---
     (P.intersection Q).isErrFree = true := by -- --- PROOF ---
  rw [HPolytope.intersection, if_pos (by rw [hP, hQ]; rfl)]
  simp only [HPolytope.isErrFree, Bool.and_eq_true,
    ParallelHybridAutomaton.aux_isZeroVec] at hP hQ ⊢
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun j => ?_, fun j => ?_⟩
  · exact Fin.addCases (motive := fun j => Fin.append P.b_error Q.b_error j = 0)
      (fun i => by rw [Fin.append_left]; exact hP.2.1 i)
      (fun i => by rw [Fin.append_right]; exact hQ.2.1 i) j
  · exact Fin.addCases (motive := fun j => Fin.append P.be_error Q.be_error j = 0)
      (fun i => by rw [Fin.append_left]; exact hP.2.2 i)
      (fun i => by rw [Fin.append_right]; exact hQ.2.2 i) j

/-- The fold of the intersections holds the points that all of them hold. -/
private theorem ParallelHybridAutomaton.aux_fold_inter {β : Type} {n : ℕ}
    (g : β → HPolytope ℝ (Vec ℝ n)) (l : List β) (P : HPolytope ℝ (Vec ℝ n))
    (hP : P.isErrFree = true) (hl : ∀ b ∈ l, (g b).isErrFree = true) (x : Vec
    ℝ n) : -- --- CONCL ---
     x ∈ (l.foldl (fun acc b => HPolytope.intersection acc (g b)) P).toSet ↔ x ∈ P.toSet ∧
      ∀ b ∈ l, x ∈ (g b).toSet := by -- --- PROOF ---
  induction l generalizing P with
  | nil => simp
  | cons b l ih =>
    have hb := hl b (List.mem_cons_self ..)
    rw [List.foldl_cons, ih _ (ParallelHybridAutomaton.aux_inter_errFree _ _ hP hb)
      (fun c hc => hl c (List.mem_cons_of_mem _ hc)),
      ← HPolytope.intersection_exact hP hb, Set.mem_inter_iff, List.forall_mem_cons, and_assoc]

/-- Two components with a joint state in common are one. -/
private theorem ParallelHybridAutomaton.aux_owner
    (comps : List (ParallelHybridAutomaton.ComponentCora ℝ N))
    (hbind : (comps.flatMap fun c => (List.finRange c.n).map c.stateBind).Nodup) (i k : ℕ)
    (c d : ParallelHybridAutomaton.ComponentCora ℝ N) (hc : comps[i]? = some c)
    (hd : comps[k]? = some d) (a : Fin c.n) (b : Fin d.n) (h : c.stateBind a =
    d.stateBind b) : -- --- CONCL ---
     i = k := by -- --- PROOF ---
  have hp := (List.nodup_flatMap.1 hbind).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  have ma : comps[i].stateBind a ∈ (List.finRange comps[i].n).map comps[i].stateBind :=
    List.mem_map_of_mem (List.mem_finRange a)
  have mb : comps[i].stateBind a ∈ (List.finRange comps[k].n).map comps[k].stateBind :=
    h ▸ List.mem_map_of_mem (List.mem_finRange b)
  rcases lt_trichotomy i k with hlt | heq | hgt
  · exact (hp i k hi hk hlt ma mb).elim
  · exact heq
  · exact (hp k i hk hi hgt mb ma).elim

/-- What one participant adds to row `R` of the summed reset. -/
private def ParallelHybridAutomaton.aux_part {M : ℕ} (x : Fin N → ℝ) (v : Fin M → ℝ) (R : Fin N)
    (l : HPolytope ℝ (Vec ℝ N) × Mat ℝ N N × Mat ℝ N M × Vec ℝ N) : ℝ :=
  ∑ s, l.2.1 R s * x s + ∑ b, l.2.2.1 R b * v b + l.2.2.2 R


-- =======================================  MAIN THEOREM  ======================================= --

set_option maxHeartbeats 400000 in -- guard and reset of one joint transition, in one proof
theorem ParallelHybridAutomaton.mergeTransitionSetsCora_bind
    (comps : List (ParallelHybridAutomaton.ComponentCora ℝ N))
    (hbind : (comps.flatMap fun c => (List.finRange c.n).map c.stateBind).Nodup)
    (herr : ∀ comp ∈ comps, ∀ t ∈ comp.trans, t.guard.isErrFree = true)
    {out : List (Σ G, ParallelHybridAutomaton.JointCora ℝ N G)}
    (h : ParallelHybridAutomaton.mergeTransitionSetsCora comps = .ok out)
    (joint : Σ G, ParallelHybridAutomaton.JointCora ℝ N G) (hj : joint ∈ out) : -- --- CONCL ---
    ∃ parts ∈ ParallelHybridAutomaton.step_participantsCora comps,
      (∀ x : Fin N → ℝ, x ∈ joint.2.1.toSet ↔ ∀ p ∈ parts, ∀ comp t, comps[p.1]? = some comp →
          comp.trans[p.2]? = some t → (fun s => x (comp.stateBind s)) ∈ t.guard.toSet) ∧
      ∀ (x : Fin N → ℝ) (u : Fin joint.1 → ℝ) (i : ℕ) comp, comps[i]? = some comp →
        ∀ r : Fin comp.n,
          let row := ∑ s, joint.2.2.1 (comp.stateBind r) s * x s
            + ∑ b, joint.2.2.2.1 (comp.stateBind r) b * u b + joint.2.2.2.2.1 (comp.stateBind r)
          (∀ j t, (i, j) ∈ parts → comp.trans[j]? = some t →
              row = ∑ s, t.A r s * x (comp.stateBind s)
                + ∑ l : Fin t.m, t.B r l * ParallelHybridAutomaton.slotValue
                    (ParallelHybridAutomaton.outputsCora comps) x u comp.binds[l.val]?
                + (t.c.getD fun _ => 0) r) ∧
          (i ∉ parts.map Prod.fst → row = x (comp.stateBind r)) := by -- --- PROOF ---
  -- the joint transition comes from one list of participants
  have hall := ParallelHybridAutomaton.aux_mapM_forall₂ _ _ h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
  have hk' : k < (ParallelHybridAutomaton.step_participantsCora comps).length :=
    hall.length_eq ▸ hk
  -- the list of participants at the same position
  have hjoint := hall.get hk' hk
  simp only [List.get_eq_getElem] at hjoint
  set parts := (ParallelHybridAutomaton.step_participantsCora comps)[k] with hparts
  have hmem : parts ∈ ParallelHybridAutomaton.step_participantsCora comps := List.getElem_mem _
  have hnd := ParallelHybridAutomaton.aux_participants_nodup comps parts hmem
  refine ⟨parts, hmem, ?_⟩
  generalize out[k] = joint at hjoint ⊢
  -- the lifted transitions, the guard, the summed and the resolved reset
  unfold ParallelHybridAutomaton.step_jointCora at hjoint
  dsimp only at hjoint
  -- name the steps of the definition
  set binds := comps.flatMap (·.binds) with hbinds
  set offsets := comps.scanl (fun o comp => o + comp.binds.length) 0 with hoffsets
  set lift := ParallelHybridAutomaton.step_participantCora (𝕋 := ℝ) comps binds.length offsets
    with hlift
  change (parts.mapM lift >>= _) = .ok joint at hjoint
  -- the lifts succeed, and there is at least one
  cases hm : parts.mapM lift with
  | error e => rw [hm] at hjoint; cases hjoint
  | ok lifted =>
    rw [hm] at hjoint
    have hpair := ParallelHybridAutomaton.aux_mapM_forall₂ _ _ hm
    cases lifted with
    | nil => cases hjoint
    | cons first rest =>
      change (LinearReset.resolveCora (𝕋 := ℝ) _ _ _ _ _ >>= _) = .ok joint at hjoint
      generalize hres : LinearReset.resolveCora (𝕋 := ℝ) _ _ _ _ _ = res at hjoint
      cases res with
      | error e => cases hjoint
      | ok resolved =>
        obtain rfl := Except.ok.inj hjoint
        -- every participant is a transition of a component, lifted
        have hone : ∀ p l, lift p = .ok l → ∃ comp t, comps[p.1]? = some comp
            ∧ comp.trans[p.2]? = some t
            ∧ ParallelHybridAutomaton.step_liftCora binds.length (offsets.getD p.1 0) comp t
              = .ok l := by
          intro p l hp
          simp only [hlift, ParallelHybridAutomaton.step_participantCora] at hp
          cases hc : comps[p.1]? with
          | none => rw [hc] at hp; cases hp
          | some comp =>
            rw [hc] at hp
            dsimp only at hp
            cases ht : comp.trans[p.2]? with
            | none => rw [ht] at hp; cases hp
            | some t =>
              rw [ht] at hp
              exact ⟨comp, t, rfl, ht, hp⟩
        -- what the lift of a transition returns
        have hstep : ∀ (o : ℕ) (comp : ParallelHybridAutomaton.ComponentCora ℝ N) t l,
            ParallelHybridAutomaton.step_liftCora binds.length o comp t = .ok l →
              ∃ hle : o + t.m ≤ binds.length ∧ t.m ≤ comp.binds.length,
                l = (HPolytope.lift_ t.guard comp.stateBind,
                  (LinearReset.lift t.A (t.c.getD fun _ => zero) N comp.stateBind false).1,
                  LinearReset.liftInput t.B N binds.length comp.stateBind
                    (fun j => ⟨o + j.val, by omega⟩),
                  (LinearReset.lift t.A (t.c.getD fun _ => zero) N comp.stateBind false).2) := by
          intro o comp t l hl
          unfold ParallelHybridAutomaton.step_liftCora at hl
          split at hl
          · rename_i hle
            exact ⟨hle, (Except.ok.inj hl).symm⟩
          · cases hl
        -- the states of a component are bound injectively
        have hinj : ∀ comp ∈ comps, Function.Injective comp.stateBind := fun comp hc a b hab =>
          List.inj_on_of_nodup_map ((List.nodup_flatMap.1 hbind).1 comp hc)
            (List.mem_finRange a) (List.mem_finRange b) hab
        -- each lifted guard: no error, and the participant's guard at the bound states
        have hfree : ∀ p l, lift p = .ok l → l.1.isErrFree = true ∧ ∀ (x : Vec ℝ N),
            x ∈ l.1.toSet ↔ ∀ comp t, comps[p.1]? = some comp → comp.trans[p.2]? = some t →
              (fun s => x (comp.stateBind s)) ∈ t.guard.toSet := by
          intro p l hp
          obtain ⟨comp, t, hc, ht, hl⟩ := hone p l hp
          obtain ⟨_, rfl⟩ := hstep _ _ _ _ hl
          have hcm := List.mem_of_getElem? hc
          refine ⟨ParallelHybridAutomaton.aux_lift_errFree _ _
            (herr comp hcm t (List.mem_of_getElem? ht)), fun x => ?_⟩
          dsimp only
          rw [HPolytope.lift_exact _ (hinj comp hcm)]
          refine ⟨fun hx comp' t' hc' ht' => ?_, fun hx => hx comp t hc ht⟩
          obtain rfl : comp = comp' := Option.some.inj (hc.symm.trans hc')
          obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
          exact hx
        -- participants and lifted transitions correspond
        have hfrom : ∀ l ∈ first :: rest, ∃ p ∈ parts, lift p = .ok l := by
          intro l hl
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hl
          have hn' : n < parts.length := hpair.length_eq ▸ hn
          exact ⟨parts[n], List.getElem_mem _, hpair.get hn' hn⟩
        have hto : ∀ p ∈ parts, ∃ l ∈ first :: rest, lift p = .ok l := by
          intro p hp
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
          have hn' : n < (first :: rest).length := hpair.length_eq ▸ hn
          exact ⟨_, List.getElem_mem hn', hpair.get hn hn'⟩
        have hfreeAll : ∀ l ∈ first :: rest, l.1.isErrFree = true := fun l hl => by
          obtain ⟨p, _, hp⟩ := hfrom l hl
          exact (hfree p l hp).1
        refine ⟨fun x => ?_, fun x u i comp hc r => ?_⟩
        · -- the guard: the intersection of the lifted guards
          dsimp only
          rw [ParallelHybridAutomaton.aux_fold_inter (fun l => l.1) rest first.1
            (hfreeAll _ (List.mem_cons_self ..))
            (fun l hl => hfreeAll l (List.mem_cons_of_mem _ hl))]
          have hcons : (x ∈ first.1.toSet ∧ ∀ l ∈ rest, x ∈ l.1.toSet)
              ↔ ∀ l ∈ first :: rest, x ∈ l.1.toSet := by rw [List.forall_mem_cons]
          rw [hcons]
          refine ⟨fun hx p hp => ?_, fun hx l hl => ?_⟩
          · obtain ⟨l, hl, hpl⟩ := hto p hp
            exact ((hfree p l hpl).2 x).1 (hx l hl)
          · obtain ⟨p, hp, hpl⟩ := hfrom l hl
            exact ((hfree p l hpl).2 x).2 (hx p hp)
        -- the reset: the resolved sum, read at a row of component `i`
        intro row
        set C := ParallelHybridAutomaton.outputsCora comps with hC
        set v := fun s : Fin binds.length => ParallelHybridAutomaton.slotValue C x u
          (some (binds.getD s.val (none, 0))) with hv
        set R := comp.stateBind r with hR
        -- the row is that of the summed reset at the slot values, plus the kept state
        have hrow : row = ((first :: rest).map (ParallelHybridAutomaton.aux_part x v R)).sum
            + if i ∈ parts.map Prod.fst then 0 else x R := by
          have h₁ := LinearReset.resolveCora_apply _ _ _ _ hres x u R
          have h₂ := LinearReset.synchronizeCora_apply
            (fun j : Fin (first :: rest).length => ((first :: rest).get j).2.1)
            (fun j => ((first :: rest).get j).2.2.1)
            (fun j => some ((first :: rest).get j).2.2.2)
            (Finset.univ.filter fun s => comps.zipIdx.any fun (comp, i) =>
              !(parts.any (·.1 = i)) && (List.finRange comp.n).any fun j => comp.stateBind j = s)
            x v R
          -- the state is kept exactly if its component does not jump
          have hid : (R ∈ Finset.univ.filter fun s => comps.zipIdx.any fun (comp, i) =>
              !(parts.any (·.1 = i)) && (List.finRange comp.n).any fun j => comp.stateBind j = s)
              ↔ i ∉ parts.map Prod.fst := by
            rw [Finset.mem_filter, List.any_eq_true]
            constructor
            · rintro ⟨-, ⟨d, n⟩, hd, hb⟩
              have hdn : comps[n]? = some d := List.mem_zipIdx_iff_getElem?.1 hd
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hb
              obtain ⟨hnot, b, hb⟩ := hb
              obtain rfl := ParallelHybridAutomaton.aux_owner comps hbind n i d comp hdn hc b r hb
              intro hin
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hin
              exact hnot p hp rfl
            · intro hin
              refine ⟨Finset.mem_univ _, (comp, i), List.mem_zipIdx_iff_getElem?.2 hc, ?_⟩
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
                List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
              exact ⟨fun p hp h => hin (List.mem_map.2 ⟨p, hp, h⟩), r, rfl⟩
          -- the sum over the positions is the sum over the list
          have hsum : (∑ j : Fin (first :: rest).length,
              (∑ s, ((first :: rest).get j).2.1 R s * x s
                + ∑ b, ((first :: rest).get j).2.2.1 R b * v b
                + (some ((first :: rest).get j).2.2.2).elim 0 (fun w => w R)))
              = ((first :: rest).map (ParallelHybridAutomaton.aux_part x v R)).sum := by
            conv_rhs => rw [← List.ofFn_get (first :: rest), List.map_ofFn, List.sum_ofFn]
            rfl
          dsimp only at h₂
          rw [hsum] at h₂
          simp only [hid, ite_not] at h₂
          rw [← h₂, ← h₁]
        -- a participant of another component adds nothing to the row
        have hzero : ∀ p l, lift p = .ok l → p.1 ≠ i →
            ParallelHybridAutomaton.aux_part x v R l = 0 := by
          intro p l hp hne
          obtain ⟨d, t, hd, _, hl⟩ := hone p l hp
          obtain ⟨_, rfl⟩ := hstep _ _ _ _ hl
          have hnot : ∀ b, d.stateBind b ≠ R := fun b hb =>
            hne (ParallelHybridAutomaton.aux_owner comps hbind p.1 i d comp hd hc b r hb)
          have h₁ := LinearReset.lift_of_not_mem t.A (t.c.getD fun _ => (zero : ℝ)) d.stateBind
            false x R hnot
          have h₂ : ∀ b, LinearReset.liftInput t.B N binds.length d.stateBind
              (fun j => ⟨offsets.getD p.1 0 + j.val, by omega⟩) R b = 0 := by
            intro b
            have : (List.finRange d.n).find? (fun j => d.stateBind j = R) = none :=
              List.find?_eq_none.2 fun j _ => by simpa using hnot j
            simp only [LinearReset.liftInput, Matrix.of_apply, this]
          unfold ParallelHybridAutomaton.aux_part
          dsimp only
          simp only [h₂, zero_mul, Finset.sum_const_zero, add_zero]
          exact h₁
        -- of the participants only that of component `i` adds to the row
        have hsingle : ∀ (ps : List (ℕ × ℕ)) ls, List.Forall₂ (fun p l => lift p = .ok l) ps ls →
            (ps.map Prod.fst).Nodup → ∀ j, (i, j) ∈ ps → ∀ l, lift (i, j) = .ok l →
              (ls.map (ParallelHybridAutomaton.aux_part x v R)).sum
                = ParallelHybridAutomaton.aux_part x v R l := by
          intro ps ls hf
          -- by induction over the pairs of participant and lift
          induction hf with
          | nil => intro _ j hj'; cases hj'
          | @cons p l₀ ps ls hp hf ih =>
            intro hn j hj' l hl
            rw [List.map_cons, List.nodup_cons] at hn
            rw [List.map_cons, List.sum_cons]
            rcases List.mem_cons.1 hj' with rfl | hj'
            · obtain rfl := Except.ok.inj (hp.symm.trans hl)
              have : (ls.map (ParallelHybridAutomaton.aux_part x v R)).sum = 0 := by
                refine List.sum_eq_zero fun a ha => ?_
                obtain ⟨l', hl', rfl⟩ := List.mem_map.1 ha
                obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem hl'
                have hn'' : n < ps.length := hf.length_eq ▸ hn'
                refine hzero _ _ (hf.get hn'' hn') fun e => hn.1 ?_
                exact List.mem_map.2 ⟨_, List.getElem_mem hn'', e⟩
              rw [this, add_zero]
            · have hne : p.1 ≠ i := fun e => hn.1 (e ▸ List.mem_map.2 ⟨(i, j), hj', rfl⟩)
              rw [hzero p l₀ hp hne, zero_add, ih hn.2 j hj' l hl]
        -- a participant: its lifted transition read at the bound state
        refine ⟨fun j t hin ht => ?_, fun hni => ?_⟩
        · obtain ⟨l, _, hl⟩ := hto _ hin
          rw [hrow, hsingle _ _ hpair hnd j hin l hl,
            if_pos (List.mem_map.2 ⟨(i, j), hin, rfl⟩), add_zero]
          obtain ⟨d, t', hd, ht', hs⟩ := hone _ _ hl
          obtain rfl : comp = d := Option.some.inj (hc.symm.trans hd)
          obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
          obtain ⟨hle, rfl⟩ := hstep _ _ _ _ hs
          have hcm := List.mem_of_getElem? hc
          have hle₁ : offsets.getD i 0 + t.m ≤ binds.length := hle.1
          have h₁ := LinearReset.lift_bind t.A (t.c.getD fun _ => (zero : ℝ)) comp.stateBind
            (hinj comp hcm) false x r
          set L := LinearReset.lift t.A (t.c.getD fun _ => zero) N comp.stateBind false with hL
          have h₂ := LinearReset.liftInput_bind (N := N) t.B comp.stateBind
            (fun j : Fin t.m => (⟨offsets.getD i 0 + j.val, by omega⟩ : Fin binds.length))
            (hinj comp hcm) (fun a b hab => Fin.ext (by
              have := congrArg Fin.val hab
              dsimp only at this
              omega)) v r
          -- its slots are those of the component, behind the offset
          have hslot : ∀ l : Fin t.m, ∀ hb : offsets.getD i 0 + l.val < binds.length,
              v ⟨offsets.getD i 0 + l.val, hb⟩
                = ParallelHybridAutomaton.slotValue C x u comp.binds[l.val]? := by
            intro l hb
            have hlb : l.val < comp.binds.length := lt_of_lt_of_le l.isLt hle.2
            obtain ⟨start, e₁, e₂⟩ := ParallelHybridAutomaton.aux_slot comps i 0 comp hc l.val hlb
            rw [Nat.zero_add] at e₁
            have e : binds.getD (offsets.getD i 0 + l.val) (none, 0) = comp.binds[l.val] := by
              rw [List.getD_eq_getElem?_getD, hoffsets, e₁, hbinds, e₂,
                List.getElem?_eq_getElem hlb]
              rfl
            simp only [hv, e, List.getElem?_eq_getElem hlb]
          -- the row of the lift is the reset's, its inputs the slot values
          unfold ParallelHybridAutomaton.aux_part
          dsimp only
          have h₁' : ∑ s, L.1 R s * x s + L.2 R
              = ∑ s, t.A r s * x (comp.stateBind s) + (t.c.getD fun _ => 0) r := h₁
          have h₂' : ∑ b, LinearReset.liftInput t.B N binds.length comp.stateBind
                (fun j => ⟨offsets.getD i 0 + j.val, by omega⟩) R b * v b
              = ∑ l : Fin t.m, t.B r l * v ⟨offsets.getD i 0 + l.val, by omega⟩ := h₂
          rw [h₂']
          simp only [hslot]
          linear_combination h₁'
        -- a component that does not jump: no participant adds to its rows
        · have : ((first :: rest).map (ParallelHybridAutomaton.aux_part x v R)).sum = 0 := by
            refine List.sum_eq_zero fun a ha => ?_
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
            obtain ⟨p, hp, hpl⟩ := hfrom l hl
            exact hzero p l hpl fun e => hni (List.mem_map.2 ⟨p, hp, e⟩)
          rw [hrow, this, zero_add, if_neg hni]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.HybridDynamics.Parallel.Operations.SlotValue
public import CORALean.HybridDynamics.Parallel.Operations.MergeFlowsLinearCora

@[expose] public section

/-!
# The merged linear flow read at a component's states is the component's flow

At the reals, where no operation rounds, the matrices `(A, B, c)` that `mergeFlowsLinearCora`
returns give, at every state of a component, the flow of that component with each input replaced by
the value of its slot: the global input or the output of the component it is bound to. So the merged
flow is the flow of the product.

## Inputs
* `comps` – components in their locations
* `x` – joint state
* `u` – global inputs
* `comp` – a component
* `r` – a state of it

## Hypotheses
* `hbind` – no two states of the components are bound to the same joint state
* `hc` – `comp` is one of the components

## Conclusion
* the merged flow at the bound state is the component's flow at the bound values
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {N G : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A fold that appends to three lists is the three concatenations. -/
private theorem ParallelHybridAutomaton.aux_foldl_append {α β γ δ : Type} (f : α → List β)
    (g : α → List γ) (h : α → List δ) (l : List α) (a : List β) (b : List γ) (c : List δ) :
    l.foldl (fun acc r => (acc.1 ++ f r, acc.2.1 ++ g r, acc.2.2 ++ h r)) (a, b, c)
      = (a ++ l.flatMap f, b ++ l.flatMap g, c ++ l.flatMap h) := by
  induction l generalizing a b c with
  | nil => simp
  | cons k l ih => simp [ih, List.append_assoc]

/-- An entry of the merged matrix is the sum of the additions to its place. -/
private theorem ParallelHybridAutomaton.aux_entry {κ : Type} [DecidableEq κ]
    (adds : List (κ × ℝ)) (k : κ) : -- --- CONCL ---
     ParallelHybridAutomaton.step_entryCora adds k = (adds.map fun p => if p.1 = k then
      p.2 else 0).sum := by -- --- PROOF ---
  have gen : ∀ acc : ℝ,
      adds.foldl (fun acc (p : κ × ℝ) => if p.1 = k then addUp acc p.2 else acc) acc
        = acc + (adds.map fun p => if p.1 = k then p.2 else 0).sum := by
    induction adds with
    | nil => simp
    | cons p l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      split
      · exact add_assoc _ _ _
      · rw [zero_add]
  exact (gen 0).trans (zero_add _)

/-- The additions of row `R` against the values `y`. -/
private def ParallelHybridAutomaton.aux_row (adds : List ((ℕ × ℕ) × ℝ)) (R : ℕ) (y : ℕ → ℝ) :
    ℝ :=
  (adds.map fun p => if p.1.1 = R then p.2 * y p.1.2 else 0).sum

/-- A row of the merged matrix times a vector is the sum over the additions to the row. -/
private theorem ParallelHybridAutomaton.aux_entry_mul {M : ℕ} (adds : List ((ℕ × ℕ) × ℝ))
    (R : ℕ) (x : Fin M → ℝ) : -- --- CONCL ---
     ∑ s : Fin M, ParallelHybridAutomaton.step_entryCora adds (R, s.val) * x s =
      ParallelHybridAutomaton.aux_row adds R fun s => if h : s < M then x ⟨s, h⟩ else
          0 := by -- --- PROOF ---
  simp only [ParallelHybridAutomaton.aux_entry, ParallelHybridAutomaton.aux_row]
  induction adds with
  | nil => simp
  | cons p l ih =>
    -- one addition at a time
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    -- the one column the addition writes to, if it is one of the matrix
    obtain ⟨⟨a, b⟩, v⟩ := p
    by_cases ha : a = R
    · subst ha
      by_cases hb : b < M
      · rw [Finset.sum_eq_single ⟨b, hb⟩]
        · simp [hb]
        · intro s _ hs
          have : b ≠ s.val := fun h => hs (Fin.ext h.symm)
          simp [this]
        · simp
      -- a column beyond the matrix: nothing is read
      · rw [Finset.sum_eq_zero]
        · simp [hb]
        · intro s _
          have : b ≠ s.val := fun h => hb (h ▸ s.isLt)
          simp [this]
    · simp [ha]

private theorem ParallelHybridAutomaton.aux_row_append (a b : List ((ℕ × ℕ) × ℝ)) (R : ℕ)
    (y : ℕ → ℝ) : ParallelHybridAutomaton.aux_row (a ++ b) R y
      = ParallelHybridAutomaton.aux_row a R y + ParallelHybridAutomaton.aux_row b R y := by
  simp [ParallelHybridAutomaton.aux_row]

private theorem ParallelHybridAutomaton.aux_row_flatMap {α : Type} (l : List α)
    (f : α → List ((ℕ × ℕ) × ℝ)) (R : ℕ) (y : ℕ → ℝ) : -- --- CONCL ---
     ParallelHybridAutomaton.aux_row (l.flatMap f) R y = (l.map fun a =>
      ParallelHybridAutomaton.aux_row (f a) R y).sum := by -- --- PROOF ---
  induction l with
  | nil => simp [ParallelHybridAutomaton.aux_row]
  | cons a l ih =>
    rw [List.flatMap_cons, ParallelHybridAutomaton.aux_row_append, ih, List.map_cons,
      List.sum_cons]

/-- Additions whose rows are all others add nothing. -/
private theorem ParallelHybridAutomaton.aux_row_zero (a : List ((ℕ × ℕ) × ℝ)) (R : ℕ)
    (y : ℕ → ℝ) (h : ∀ p ∈ a, p.1.1 ≠ R) : ParallelHybridAutomaton.aux_row a R y = 0 := by
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  exact if_neg (h p hp)

/-- A sum over a list in which only one element contributes. -/
private theorem ParallelHybridAutomaton.aux_sum_single {α : Type} (pre post : List α) (a : α)
    (F : α → ℝ) (h : ∀ b ∈ pre ++ post, F b = 0) : -- --- CONCL ---
     ((pre ++ a :: post).map F).sum = F a := by -- --- PROOF ---
  have zero : ∀ l : List α, (∀ b ∈ l, F b = 0) → (l.map F).sum = 0 := fun l hl =>
    List.sum_eq_zero fun v hv => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
      exact hl b hb
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    zero pre fun b hb => h b (List.mem_append_left _ hb),
    zero post fun b hb => h b (List.mem_append_right _ hb), zero_add, add_zero]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ParallelHybridAutomaton.mergeFlowsLinearCora_bind
    (comps : List (ParallelHybridAutomaton.ComponentCora ℝ N))
    (hbind : (comps.flatMap fun c => (List.finRange c.n).map c.stateBind).Nodup)
    (x : Fin N → ℝ) (u : Fin G → ℝ) (comp : ParallelHybridAutomaton.ComponentCora ℝ N)
    (hc : comp ∈ comps) (r : Fin comp.n) : -- --- CONCL ---
    let out := ParallelHybridAutomaton.mergeFlowsLinearCora G comps
    ∑ s, out.1 (comp.stateBind r) s * x s + ∑ a, out.2.1 (comp.stateBind r) a * u a
        + out.2.2 (comp.stateBind r)
      = ∑ s, comp.A r s * x (comp.stateBind s)
        + ∑ j, comp.B r j * ParallelHybridAutomaton.slotValue
            (ParallelHybridAutomaton.outputsCora comps) x u comp.binds[j.val]?
        + comp.c r := by -- --- PROOF ---
  intro out
  set C := ParallelHybridAutomaton.outputsCora comps with hC
  set R := (comp.stateBind r).val with hR
  -- the joint state and the global inputs, by number
  set y : ℕ → ℝ := fun s => if h : s < N then x ⟨s, h⟩ else 0 with hy
  set w : ℕ → ℝ := fun a => if h : a < G then u ⟨a, h⟩ else 0 with hw
  -- the additions of one component, as three concatenations
  set ownA := fun (c : ParallelHybridAutomaton.ComponentCora ℝ N) (k : Fin c.n) =>
    (List.finRange c.n).map fun j => (((c.stateBind k).val, (c.stateBind j).val), c.A k j)
    with hownA
  set input := ParallelHybridAutomaton.step_inputCora (𝕋 := ℝ) (N := N) C with hinput
  -- the fold of `step_addsCora` is three concatenations
  have hadds : ∀ c : ParallelHybridAutomaton.ComponentCora ℝ N,
      ParallelHybridAutomaton.step_addsCora C c
        = ((List.finRange c.n).flatMap (fun k => ownA c k ++
              ((List.finRange c.m).map (input c k)).flatMap (·.1)),
           (List.finRange c.n).flatMap (fun k => ((List.finRange c.m).map (input c k)).flatMap
           (·.2)),
           (List.finRange c.n).flatMap (fun k => [((c.stateBind k).val, c.c k)])) := by
    intro c
    have := ParallelHybridAutomaton.aux_foldl_append
      (fun k => ownA c k ++ ((List.finRange c.m).map (input c k)).flatMap (·.1))
      (fun k => ((List.finRange c.m).map (input c k)).flatMap (·.2))
      (fun k => [((c.stateBind k).val, c.c k)]) (List.finRange c.n) [] [] []
    simp only [List.nil_append] at this
    rw [← this]
    unfold ParallelHybridAutomaton.step_addsCora
    congr 1
    funext acc k
    simp only [hownA, hinput, List.append_assoc]
  -- every row of a component's additions is one of its bound states
  have hrows : ∀ (c : ParallelHybridAutomaton.ComponentCora ℝ N) (k : Fin c.n) (j : Fin c.m),
      (∀ p ∈ (input c k j).1, p.1.1 = (c.stateBind k).val) ∧
        ∀ p ∈ (input c k j).2, p.1.1 = (c.stateBind k).val := by
    intro c k j
    simp only [hinput, ParallelHybridAutomaton.step_inputCora]
    split
    · simp
    · split
      · split
        · refine ⟨fun p hp => ?_, by simp⟩
          obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 hp
          split at hs
          · rw [← Option.some.inj hs]
          · cases hs
        · simp
      · simp
    · simp
  -- the states of the other components are other joint states
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hc
  have hnodup := hbind
  rw [hsplit, List.flatMap_append, List.flatMap_cons] at hnodup
  obtain ⟨_, htail, hpre⟩ := List.nodup_append.1 hnodup
  obtain ⟨hown, _, hpost⟩ := List.nodup_append.1 htail
  have hother : ∀ c ∈ pre ++ post, ∀ k : Fin c.n, (c.stateBind k).val ≠ R := by
    intro c hcm k h
    have e : c.stateBind k = comp.stateBind r := Fin.ext h
    have mine : comp.stateBind r ∈ (List.finRange comp.n).map comp.stateBind :=
      List.mem_map_of_mem (List.mem_finRange r)
    have theirs : ∀ l : List (ParallelHybridAutomaton.ComponentCora ℝ N), c ∈ l →
        comp.stateBind r ∈ l.flatMap fun c => (List.finRange c.n).map c.stateBind := fun l hl =>
      List.mem_flatMap.2 ⟨c, hl, e ▸ List.mem_map_of_mem (List.mem_finRange k)⟩
    rcases List.mem_append.1 hcm with h' | h'
    · exact hpre _ (theirs pre h') _ (List.mem_append_left _ mine) rfl
    · exact hpost _ mine _ (theirs post h') rfl
  -- within the component only the state `r` writes into the row
  have hinj : Function.Injective comp.stateBind := fun a b h =>
    List.inj_on_of_nodup_map hown (List.mem_finRange a) (List.mem_finRange b) h
  have hmine : ∀ (F : Fin comp.n → List ((ℕ × ℕ) × ℝ)) (z : ℕ → ℝ),
      (∀ k, ∀ p ∈ F k, p.1.1 = (comp.stateBind k).val) →
      ParallelHybridAutomaton.aux_row ((List.finRange comp.n).flatMap F) R z
        = ParallelHybridAutomaton.aux_row (F r) R z := by
    intro F z hF
    rw [ParallelHybridAutomaton.aux_row_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_eq_single r (fun k _ hk => ?_) (by simp)
    exact ParallelHybridAutomaton.aux_row_zero _ _ _ fun p hp h =>
      hk (hinj (Fin.ext ((hF k p hp).symm.trans h)))
  -- the two rows of the inputs together are the value of the slot
  have hslot : ∀ j : Fin comp.m,
      ParallelHybridAutomaton.aux_row (input comp r j).1 R y
          + ParallelHybridAutomaton.aux_row (input comp r j).2 R w
        = comp.B r j * ParallelHybridAutomaton.slotValue C x u comp.binds[j.val]? := by
    intro j
    simp only [hinput, ParallelHybridAutomaton.step_inputCora]
    rcases hb : comp.binds[j.val]? with _ | ⟨_ | d, l⟩
    · simp [ParallelHybridAutomaton.aux_row, ParallelHybridAutomaton.slotValue]
    · simp [ParallelHybridAutomaton.aux_row, ParallelHybridAutomaton.slotValue, hw, ← hR]
    -- an output of a component: its row of the output matrix, column by column
    · rcases hd : C[d]? with _ | ⟨p, Cd⟩
      · simp [ParallelHybridAutomaton.aux_row, ParallelHybridAutomaton.slotValue, hd]
      · by_cases hl : l < p
        · have hmap : ((List.range N).filterMap fun s => if hs : s < N then
              some (((comp.stateBind r).val, s), mulUp (comp.B r j) (Cd ⟨l, hl⟩ ⟨s, hs⟩))
              else none)
              = (List.finRange N).map fun s =>
                ((R, s.val), comp.B r j * Cd ⟨l, hl⟩ s) := by
            rw [← List.map_coe_finRange_eq_range, List.filterMap_map,
              ← List.filterMap_eq_map]
            congr 1
            funext s
            simp only [Function.comp_apply, s.isLt, dif_pos]
            rfl
          simp only [hd, hl, dif_pos, hmap, ParallelHybridAutomaton.slotValue]
          simp only [ParallelHybridAutomaton.aux_row, List.map_map, List.map_nil, List.sum_nil,
            add_zero, ← Fin.sum_univ_def, Function.comp_apply, if_true, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [hy, s.isLt, dif_pos, Fin.eta, mul_assoc]
        · simp [ParallelHybridAutomaton.aux_row, ParallelHybridAutomaton.slotValue, hd, hl]
  -- the state matrix: the component's own block and its inputs from outputs
  have hA : ∑ s, out.1 (comp.stateBind r) s * x s
      = ∑ s, comp.A r s * x (comp.stateBind s)
        + ∑ j, ParallelHybridAutomaton.aux_row (input comp r j).1 R y := by
    have := ParallelHybridAutomaton.aux_entry_mul
      ((comps.map (ParallelHybridAutomaton.step_addsCora C)).flatMap (·.1)) R x
    refine this.trans ?_
    -- only the component's own additions reach the row
    rw [List.flatMap_map, ParallelHybridAutomaton.aux_row_flatMap, hsplit,
      ParallelHybridAutomaton.aux_sum_single _ _ comp]
    · rw [hadds, hmine]
      · rw [ParallelHybridAutomaton.aux_row_append, ParallelHybridAutomaton.aux_row_flatMap,
          List.map_map, ← Fin.sum_univ_def]
        congr 1
        simp only [hownA, ParallelHybridAutomaton.aux_row, List.map_map, ← Fin.sum_univ_def,
          Function.comp_apply, ← hR, if_true]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [(comp.stateBind s).isLt, dif_pos, Fin.eta]
      -- each of them writes into the row of its state
      · intro k p hp
        rcases List.mem_append.1 hp with h | h
        · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
          rfl
        · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 h
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
          exact (hrows comp k j).1 p hpq
    -- the other components write into other rows
    · intro c hcm
      refine ParallelHybridAutomaton.aux_row_zero _ _ _ fun p hp => ?_
      rw [hadds] at hp
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 hp
      rcases List.mem_append.1 hk with h | h
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
        exact hother c hcm k
      · obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 h
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
        rw [(hrows c k j).1 p hpq]
        exact hother c hcm k
  -- the input matrix: the inputs bound to global inputs
  have hB : ∑ a, out.2.1 (comp.stateBind r) a * u a
      = ∑ j, ParallelHybridAutomaton.aux_row (input comp r j).2 R w := by
    have := ParallelHybridAutomaton.aux_entry_mul
      ((comps.map (ParallelHybridAutomaton.step_addsCora C)).flatMap (·.2.1)) R u
    refine this.trans ?_
    rw [List.flatMap_map, ParallelHybridAutomaton.aux_row_flatMap, hsplit,
      ParallelHybridAutomaton.aux_sum_single _ _ comp]
    · rw [hadds, hmine]
      · rw [ParallelHybridAutomaton.aux_row_flatMap, List.map_map, ← Fin.sum_univ_def]
        rfl
      -- each addition writes into the row of its state
      · intro k p hp
        obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
        exact (hrows comp k j).2 p hpq
    · intro c hcm
      refine ParallelHybridAutomaton.aux_row_zero _ _ _ fun p hp => ?_
      rw [hadds] at hp
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 hp
      obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hk
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
      rw [(hrows c k j).2 p hpq]
      exact hother c hcm k
  -- the offset: one addition per state
  have hcc : out.2.2 (comp.stateBind r) = comp.c r := by
    refine (ParallelHybridAutomaton.aux_entry _ R).trans ?_
    -- over any list of components: the offsets of the states bound to `R`
    have flat : ∀ l : List (ParallelHybridAutomaton.ComponentCora ℝ N),
        (((l.map (ParallelHybridAutomaton.step_addsCora C)).flatMap (·.2.2)).map fun p =>
            if p.1 = R then p.2 else 0).sum
          = (l.map fun c => ∑ k : Fin c.n, if (c.stateBind k).val = R then c.c k else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        rw [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, ih,
          List.map_cons, List.sum_cons, hadds]
        dsimp only
        rw [← List.map_eq_flatMap, List.map_map, Fin.sum_univ_def]
        rfl
    -- among them only that of the state `r` itself
    rw [flat, hsplit, ParallelHybridAutomaton.aux_sum_single _ _ comp]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos hR.symm]
      · intro k _ hk
        exact if_neg fun h => hk (hinj (Fin.ext h))
      · simp
    · intro c hcm
      exact Finset.sum_eq_zero fun k _ => if_neg (hother c hcm k)
  rw [hA, hB, hcc]
  simp only [← hslot, Finset.sum_add_distrib]
  ring

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

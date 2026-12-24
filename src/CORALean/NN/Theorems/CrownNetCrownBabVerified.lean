module

public import CORALean.NN.Operations.CrownNetCrownBab
public import CORALean.NN.Theorems.CrownNetMeetsSplit
public import CORALean.NN.Theorems.CrownNetGuidedBoundHolds
public import CORALean.NN.Theorems.CrownNetRootNodeMeets

@[expose] public section

/-!
# A property that the branch and bound over ReLU splits verifies holds

Every node's bounds hold at its inputs (`CrownNet.nodeBound_holds`), and an input of a node lies in
one of its children (`CrownNet.meets_split`). So where the stack runs empty, every input of the box
lies in a node that some row verified. Which neuron is split, the ascent and the check play no part.

## Inputs
* `F` – the chain
* `A` – the rows
* `b` – their offsets
* `x₀` – the box's center
* `r` – the box's radius
* `o` – the options
* `check` – the check of candidate counterexamples
* `guide` – where the slopes and multipliers come from
* `next` – the neurons split next
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hv` – the search ends verified
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`

## Conclusion
* some row exceeds its offset by more than the margin at `y`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k K : ℕ} {C : Type}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry of a vector built entry by entry. -/
private theorem CrownBab.aux_get_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (j : Fin m) :
    (Vector.ofFn f).get j = f j := by
  rw [Vector.get]
  simp

/-- A node of a batch comes back. -/
private theorem CrownBab.aux_mem {α : Type} {Q : α → α → Prop} {l l' : List α}
    (h : List.Forall₂ Q l l') {a : α} (ha : a ∈ l) : -- --- CONCL ---
    ∃ b ∈ l', Q a b := by -- --- PROOF ---
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h'⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- A closed node's best row exceeds the margin where the bounds hold. -/
private theorem CrownBab.aux_closed {margin : 𝕋} {N : CrownBab.Node 𝕋 n K} {v : Fin K → ℝ}
    (hb : ∀ i, toReal (N.best.get i) ≤ v i) (h : N.closed margin = true) :
    ∃ i, toReal margin < v i := by
  obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
  exact ⟨i, (toReal_lt_of_ltStrict hi).trans_le (hb i)⟩

/-- Where the search ends verified, a row exceeds the margin at the inputs of every node of the
stack whose best bounds hold. -/
private theorem CrownNet.aux_search (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x₀ r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (next : Option CrownBab.Branching)
    {x : Vec ℝ n} {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j))
    (h : F.Traces x y) (fuel : ℕ) (stack : List (List (CrownBab.Node 𝕋 n K))) (m c : ℕ)
    (margin : Option 𝕋) (seen : List (List 𝕋))
    (hv : (F.step_search A b x₀ r o check guide next fuel stack m c margin seen).1 = .verified)
    {N : CrownBab.Node 𝕋 n K} (hN : N ∈ stack.flatten) (hin : F.Meets N.signs x)
    (hb : ∀ i, toReal (N.best.get i) ≤
      ∑ j, toReal (A i j) * y j - toReal (b i)) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A i j) * y j - toReal (b i) := by -- --- PROOF ---
  induction fuel generalizing stack m c margin seen N with
  | zero => cases stack <;> simp_all [CrownNet.step_search]
  | succ fuel ih =>
    cases stack with
    | nil => simp at hN
    | cons top stack =>
      rw [CrownNet.step_search] at hv
      extract_lets children opens nodes closed seen' sorted low at hv
      set keep := top.length - max 1 (o.batch / 2) with hkeep
      set parents := top.drop keep with hparents
      set rest := if keep = 0 then stack else top.take keep :: stack with hrest'
      split at hv
      · simp at hv
      rename_i hnext
      -- the node is not of this batch, or a parent
      have hcase : N ∈ rest.flatten ∨ N ∈ parents := by
        rw [List.flatten_cons, List.mem_append] at hN
        rcases hN with hN | hN
        · rw [← List.take_append_drop keep top, List.mem_append] at hN
          rcases hN with hN | hN
          · left
            have h0 : keep ≠ 0 := fun h0 => by simp [h0] at hN
            simp only [hrest', if_neg h0, List.flatten_cons, List.mem_append]
            exact Or.inl hN
          · exact Or.inr hN
        · left
          rw [hrest']
          split_ifs
          · exact hN
          · exact List.mem_append_right _ hN
      -- a node of the stack that goes on, by induction
      have hrest : ∀ st, (∀ N ∈ rest.flatten, N ∈ st.flatten) →
          ∀ m c margin seen,
          (F.step_search A b x₀ r o check guide next fuel st m c margin seen).1 = .verified →
          N ∈ rest.flatten → ∃ i, toReal o.margin < ∑ j, toReal (A i j) * y j - toReal (b i) :=
        fun st hst m c margin seen hv hN => ih st m c margin seen hv (hst N hN) hin hb
      -- a parent: the child that holds the input is verified or open
      have hchild : N ∈ parents →
          (∃ i, toReal o.margin < ∑ j, toReal (A i j) * y j - toReal (b i)) ∨
          ∃ M ∈ opens, F.Meets M.signs x ∧ ∀ i, toReal (M.best.get i) ≤
            ∑ j, toReal (A i j) * y j - toReal (b i) := by
        intro hN
        have hne : N.next.isNone = false :=
          Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr hnext) N hN)
        obtain ⟨⟨j, i⟩, hnx⟩ := Option.isSome_iff_exists.mp
          (by rw [← Option.not_isNone, hne]; rfl)
        obtain ⟨s, hs, hmem⟩ : ∃ s, F.Meets (N.step_child s).signs x ∧ N.step_child s ∈
            parents.map (·.step_child 1) ++ parents.map (·.step_child (-1)) := by
          rcases F.meets_split N.signs j i hin with h' | h'
          · exact ⟨1, by simpa [CrownBab.Node.step_child, hnx] using h',
              List.mem_append_left _ (List.mem_map_of_mem hN)⟩
          · exact ⟨-1, by simpa [CrownBab.Node.step_child, hnx] using h',
              List.mem_append_right _ (List.mem_map_of_mem hN)⟩
        have hbs : (N.step_child s).best = N.best := by simp [CrownBab.Node.step_child, hnx]
        -- its bounds, the better of its own and the parent's
        obtain ⟨M, hM, ⟨hMs, hMb⟩, hrow⟩ :=
          CrownBab.aux_mem (F.guidedBound_holds A b x₀ r o hx h o.steps guide _ _) hmem
        rw [← hMs] at hs
        let M' : CrownBab.Node 𝕋 n K :=
          { M with best := Vector.ofFn fun i => maximum (M.rows.get i).best (M.best.get i) }
        have hM' : M' ∈ children := List.mem_map_of_mem hM
        have hb' : ∀ i, toReal (M'.best.get i) ≤ ∑ j, toReal (A i j) * y j - toReal (b i) := by
          intro i
          simp only [M', CrownBab.aux_get_ofFn, toReal_maximum]
          exact max_le (hrow hs i) (by rw [hMb, hbs]; exact hb i)
        by_cases hc : M'.closed o.margin = true
        · exact Or.inl (CrownBab.aux_closed hb' hc)
        · -- its number in the batch
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hM'
          refine Or.inr ⟨_, List.mem_map_of_mem (a := (M', j)) (List.mem_filter.mpr
            ⟨List.mem_zipIdx_iff_getElem?.mpr hj, by simpa using hc⟩), ?_⟩
          cases next <;> exact ⟨hs, hb'⟩
      split at hv
      · -- no child is open
        rename_i hopen
        rcases hcase with hN | hN
        · exact hrest _ (fun _ h => h) _ _ _ _ hv hN
        · rcases hchild hN with h' | ⟨M, hM, -⟩
          · exact h'
          · simp [List.isEmpty_iff.mp hopen] at hM
      · split at hv
        · simp at hv
        · split at hv
          · simp at hv
          · -- the open children are on the stack
            rcases hcase with hN | hN
            · exact hrest _ (fun _ h => by
                rw [List.flatten_cons]; exact List.mem_append_right _ h) _ _ _ _ hv hN
            · rcases hchild hN with h' | ⟨M, hM, hs, hMb⟩
              · exact h'
              · exact ih _ _ _ _ _ hv
                  (by rw [List.flatten_cons]; exact List.mem_append_left _ hM) hs hMb


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.crownBab_verified (F : CrownNet 𝕋 n k) (A : Mat 𝕋 K k) (b : Vec 𝕋 K)
    (x₀ r : Vec 𝕋 n) (o : CrownBab.Options 𝕋) (check : List (Vector 𝕋 n) → Option C)
    (guide : Option (CrownBab.Guide 𝕋)) (next : Option CrownBab.Branching)
    (hv : (F.crownBab A b x₀ r o check guide next).verdict = .verified) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) : -- --- CONCL ---
    ∃ i, toReal o.margin < ∑ j, toReal (A i j) * y j - toReal (b i) := by -- --- PROOF ---
  unfold CrownNet.crownBab at hv
  extract_lets start roots best at hv
  -- the root's bounds hold, and the root holds the input
  obtain ⟨R, hR, hs, hb⟩ := CrownBab.aux_mem
    (F.guidedBound_holds A b x₀ r o hx h o.rootSteps guide 0 [start]) (List.mem_singleton.mpr rfl)
  have hmem : R.own ∈ roots := List.mem_map_of_mem hR
  have hin : F.Meets R.signs x := by
    rw [hs.1]
    exact F.rootNode_meets x₀ x
  have hbest : ∀ i, toReal (R.own.best.get i) ≤ ∑ j, toReal (A i j) * y j - toReal (b i) :=
    fun i => by
      simp only [CrownBab.Node.own, CrownBab.aux_get_ofFn]
      exact hb hin i
  split at hv
  · -- a row of the root decides
    rename_i hall
    exact CrownBab.aux_closed hbest (List.all_eq_true.mp hall _ hmem)
  · split at hv
    · simp at hv
    · refine CrownNet.aux_search F A b x₀ r o check guide next hx h o.batches _ _ _ _ _ hv
        (N := F.step_next next 0 R.own) ?_ (by cases next <;> exact hin)
        (by cases next <;> exact hbest)
      simpa using ⟨_, hmem, rfl⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.ExprSameEval
public import CORALean.Global.SpaceExProduct
public import CORALean.HybridDynamics.Theorems.SpaceExConditionFloatHolds
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# A run of the product of two automata is a run of both

In the location of a pair the derivatives are those that both locations give and the invariant
holds where both hold. A step of the product from a pair is a step of both automata together, on a
label that both use, or a step of one of them while the other stays where it is. So a run of the
product is a run of both components.

## Inputs
* `a` – locations of the first automaton
* `b` – locations of the second automaton
* `out` – locations of the product
* `i` – location of the first
* `j` – location of the second
* `s` – the first location
* `t` – the second location

## Hypotheses
* `h` – the product is built
* `hs` – `s` is the location `i` of the first automaton
* `ht` – `t` is the location `j` of the second

## Conclusion
* its derivatives, invariant and steps are those of both
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Adding one assignment adds its condition. -/
private lemma aux_add (env d : ℕ → ℝ) (a r : List (ℕ × ExprData 𝕋)) (y : ℕ × ExprData 𝕋)
    (h : SpaceEx.addAssignment a y = .ok r) : -- --- CONCL ---
    SpaceEx.Assigns env d r ↔ SpaceEx.Assigns env d a ∧ d y.1 = y.2.eval env := by -- --- PROOF ---
  unfold SpaceEx.addAssignment at h
  split at h
  · cases h
    unfold SpaceEx.Assigns
    simp only [List.forall_mem_append, List.forall_mem_singleton]
  · rename_i x hx
    split_ifs at h with hs
    cases h
    have hmem := List.mem_of_find?_eq_some hx
    have hk : x.1 = y.1 := by simpa using List.find?_some hx
    refine ⟨fun hr => ⟨hr, ?_⟩, fun hr => hr.1⟩
    rw [← hk, hr x hmem, ExprData.eval_of_sameText hs]

/-- The joined assignments hold where both do. -/
private lemma aux_join (env d : ℕ → ℝ) (b : List (ℕ × ExprData 𝕋)) : -- --- CONCL ---
    ∀ a r, SpaceEx.join a b = .ok r →
      (SpaceEx.Assigns env d r ↔ SpaceEx.Assigns env d a ∧ SpaceEx.Assigns env d b)
    := by -- --- PROOF ---
  -- assignment by assignment
  induction b with
  | nil =>
    intro a r h
    cases h
    simp [SpaceEx.Assigns]
  | cons y rest ih =>
    intro a r h
    simp only [SpaceEx.join, List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i a1 h1
    rw [ih a1 r h, aux_add env d a a1 y h1]
    unfold SpaceEx.Assigns
    rw [List.forall_mem_cons, and_assoc]

/-- What a list built step by step contains. -/
private lemma aux_mapM {α β : Type} (f : α → Except String β) : -- --- CONCL ---
    ∀ (l : List α) (r : List β), l.mapM f = .ok r →
      (∀ y ∈ r, ∃ x ∈ l, f x = .ok y) ∧ ∀ x ∈ l, ∃ y ∈ r, f x = .ok y := by -- --- PROOF ---
  intro l
  induction l with
  | nil =>
    intro r h
    cases h
    simp
  | cons a rest ih =>
    intro r h
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    rename_i b hb
    split at h
    · cases h
    rename_i bs hbs
    cases h
    obtain ⟨h1, h2⟩ := ih bs hbs
    -- an entry of the result is the image of an entry of the list, and back
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, he⟩ := h1 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨y, hy, he⟩ := h2 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, he⟩


/-- The location of one pair has the derivatives, the invariant and the steps of both. -/
private lemma aux_pair (n i j : ℕ) (shared : List String) (s t m : SpaceEx.Mode 𝕋)
    (h : SpaceEx.productMode n shared i j s t = .ok m) : -- --- CONCL ---
    (∀ env d : ℕ → ℝ,
      SpaceEx.Assigns env d m.flow ↔
        SpaceEx.Assigns env d s.flow ∧ SpaceEx.Assigns env d t.flow) ∧
    (∀ env : ℕ → ℝ, (∀ c ∈ m.invariant, c.Holds env) ↔
      (∀ c ∈ s.invariant, c.Holds env) ∧ ∀ c ∈ t.invariant, c.Holds env) ∧
    ∀ (env env' : ℕ → ℝ) (label : String) (target : ℕ),
      (∃ z ∈ m.jumps, z.label = label ∧ z.target = target ∧ z.IsEnabled env env') ↔
        (shared.contains label = true ∧ ∃ x ∈ s.jumps, ∃ y ∈ t.jumps,
          x.label = label ∧ y.label = label ∧ target = x.target * n + y.target ∧
            x.IsEnabled env env' ∧ y.IsEnabled env env') ∨
        (shared.contains label = false ∧
          ((∃ x ∈ s.jumps, x.label = label ∧ target = x.target * n + j ∧ x.IsEnabled env env') ∨
            ∃ y ∈ t.jumps, y.label = label ∧ target = i * n + y.target ∧
              y.IsEnabled env env')) := by -- --- PROOF ---
  -- the flow and the invariant are joined
  simp only [SpaceEx.productMode, bind, Except.bind] at h
  split at h
  · cases h
  rename_i flow hflow
  split at h
  · cases h
  rename_i jumps hjumps
  cases h
  refine ⟨fun env d => aux_join env d _ _ _ hflow, fun env => List.forall_mem_append,
    fun env env' label target => ?_⟩
  -- the jumps of the pair
  simp only [SpaceEx.productJumps, bind, Except.bind] at hjumps
  split at hjumps
  · cases hjumps
  rename_i first hfirst
  cases hjumps
  obtain ⟨hf1, hf2⟩ := aux_mapM _ _ _ hfirst
  -- a synchronised jump is enabled where both are
  have sync : ∀ (x y z : SpaceEx.Jump 𝕋),
      (do
        let reset ← SpaceEx.join x.reset y.reset
        pure (⟨x.target * n + y.target, x.label, x.guard ++ y.guard, reset⟩ : SpaceEx.Jump 𝕋) :
          Except String (SpaceEx.Jump 𝕋)) = .ok z →
        z.label = x.label ∧ z.target = x.target * n + y.target ∧
          (z.IsEnabled env env' ↔ x.IsEnabled env env' ∧ y.IsEnabled env env') := by
    intro x y z hz
    simp only [bind, Except.bind] at hz
    split at hz
    · cases hz
    rename_i reset hr
    cases hz
    refine ⟨rfl, rfl, ?_⟩
    unfold SpaceEx.Jump.IsEnabled
    rw [List.forall_mem_append, aux_join env env' _ _ _ hr]
    tauto
  -- a jump of the product is a step of both or of one
  constructor
  · rintro ⟨z, hz, rfl, rfl, hen⟩
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨zs, hzs, hz⟩ := List.mem_flatten.1 hz
      obtain ⟨x, hx, he⟩ := hf1 zs hzs
      split_ifs at he with hs
      · cases he
        rw [List.mem_singleton] at hz
        subst hz
        exact Or.inr ⟨by simpa using hs, Or.inl ⟨x, hx, rfl, rfl, hen⟩⟩
      · obtain ⟨y, hy, hxy⟩ := (aux_mapM _ _ _ he).1 z hz
        rw [List.mem_filter, beq_iff_eq] at hy
        obtain ⟨hl, ht, hiff⟩ := sync x y z hxy
        rw [hl, ht]
        exact Or.inl ⟨by simpa using hs, x, hx, y, hy.1, rfl, hy.2, rfl, hiff.1 hen⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_filter] at hy
      exact Or.inr ⟨by simpa using hy.2, Or.inr ⟨y, hy.1, rfl, rfl, hen⟩⟩
  -- and each such step is a jump of the product
  · rintro (⟨hs, x, hx, y, hy, rfl, hl, rfl, hx', hy'⟩ |
      ⟨hs, ⟨x, hx, rfl, rfl, hen⟩ | ⟨y, hy, rfl, rfl, hen⟩⟩)
    · obtain ⟨zs, hzs, he⟩ := hf2 x hx
      rw [if_neg (by simp [List.contains_iff_mem.1 hs])] at he
      obtain ⟨z, hz, hxy⟩ := (aux_mapM _ _ _ he).2 y
        (List.mem_filter.2 ⟨hy, beq_iff_eq.2 hl⟩)
      obtain ⟨hzl, hzt, hiff⟩ := sync x y z hxy
      exact ⟨z, List.mem_append_left _ (List.mem_flatten.2 ⟨zs, hzs, hz⟩), hzl, hzt,
        hiff.2 ⟨hx', hy'⟩⟩
    · obtain ⟨zs, hzs, he⟩ := hf2 x hx
      rw [if_pos (by simpa using hs)] at he
      cases he
      exact ⟨_, List.mem_append_left _ (List.mem_flatten.2 ⟨_, hzs, List.mem_singleton_self _⟩),
        rfl, rfl, hen⟩
    · refine ⟨{ y with target := i * n + y.target }, List.mem_append_right _
        (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using hs⟩, rfl⟩), rfl, rfl, hen⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The product holds at `[i][j]` the location of the pair, with the derivatives, the invariant and
the steps of both. -/
theorem SpaceEx.productModes_runs (a b : List (SpaceEx.Mode 𝕋))
    {out : List (List (SpaceEx.Mode 𝕋))} (h : SpaceEx.productModes a b = .ok out) (i j : ℕ)
    {s t : SpaceEx.Mode 𝕋} (hs : a[i]? = some s) (ht : b[j]? = some t) : -- --- CONCL ---
    let shared := (SpaceEx.labels a).filter (SpaceEx.labels b).contains
    ∃ row m, out[i]? = some row ∧ row[j]? = some m ∧
      (∀ env d : ℕ → ℝ, SpaceEx.Assigns env d m.flow ↔
        SpaceEx.Assigns env d s.flow ∧ SpaceEx.Assigns env d t.flow) ∧
      (∀ env : ℕ → ℝ, (∀ c ∈ m.invariant, c.Holds env) ↔
        (∀ c ∈ s.invariant, c.Holds env) ∧ ∀ c ∈ t.invariant, c.Holds env) ∧
      ∀ (env env' : ℕ → ℝ) (label : String) (target : ℕ),
        (∃ z ∈ m.jumps, z.label = label ∧ z.target = target ∧ z.IsEnabled env env') ↔
          (shared.contains label = true ∧ ∃ x ∈ s.jumps, ∃ y ∈ t.jumps,
            x.label = label ∧ y.label = label ∧ target = x.target * b.length + y.target ∧
              x.IsEnabled env env' ∧ y.IsEnabled env env') ∨
          (shared.contains label = false ∧
            ((∃ x ∈ s.jumps, x.label = label ∧ target = x.target * b.length + j ∧
                x.IsEnabled env env') ∨
              ∃ y ∈ t.jumps, y.label = label ∧ target = i * b.length + y.target ∧
                y.IsEnabled env env')) := by -- --- PROOF ---
  -- the entry of the pair in the list of lists
  intro shared
  simp only [SpaceEx.productModes] at h
  -- the entry `k` of a list built step by step
  have get : ∀ {α β : Type} (f : α → Except String β) (l : List α) (r : List β),
      l.mapM f = .ok r → ∀ (k : ℕ) (x : α), l[k]? = some x →
        ∃ y, r[k]? = some y ∧ f x = .ok y := by
    intro α β f l
    induction l with
    | nil => intro r _ k x hx; simp at hx
    | cons c rest ih =>
      intro r hr k x hx
      simp only [List.mapM_cons, bind, Except.bind] at hr
      split at hr
      · cases hr
      rename_i y hy
      split at hr
      · cases hr
      rename_i ys hys
      cases hr
      -- the first entry or a later one
      cases k with
      | zero =>
        cases hx
        exact ⟨y, rfl, hy⟩
      | succ k => exact ih ys hys k x hx
  obtain ⟨row, hrow, h1⟩ := get _ _ _ h i (s, i) (by simp [List.getElem?_zipIdx, hs])
  obtain ⟨m, hm, h2⟩ := get _ _ _ h1 j (t, j) (by simp [List.getElem?_zipIdx, ht])
  exact ⟨row, m, hrow, hm, aux_pair b.length i j shared s t m h2⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.ExprAffineFloatEval
public import CORALean.HybridDynamics.Theorems.SpaceExConditionFloatHolds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The polytope of a conjunction of affine conditions

At `ℝ`, with exact elementary functions, the rows that `SpaceEx.polytopeFloat` returns for
conditions are met by a point exactly if it meets the conditions (a strict one read as `≤`, as a
polytope is closed). This is the invariant, the guard or the forbidden region of a SpaceEx model.

## Inputs
* `elem` – value of an elementary function
* `vars` – variables of the states, in the order of the dimensions
* `vars_nodup` – no variable is two states
* `conds` – conditions
* `empty` – whether a condition without variables fails
* `rows` – rows of the polytope
* `env` – value of every variable

## Hypotheses
* `helem` – the elementary functions are the real ones
* `h` – every condition is affine

## Conclusion
* the point meets the conditions iff it meets the polytope
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Equal values at `ℝ` are one number. -/
private lemma aux_same {x y : ℝ} : SpaceEx.same x y = true ↔ x = y := by
  unfold SpaceEx.same
  change (decide (x ≤ y) && decide (y ≤ x)) = true ↔ x = y
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Lists of equal values are one list. -/
private lemma aux_sameList {x y : List ℝ} (h : SpaceEx.sameList x y = true) : -- --- CONCL ---
    x = y
    := by -- --- PROOF ---
  unfold SpaceEx.sameList at h
  rw [Bool.and_eq_true] at h
  have hl : x.length = y.length := beq_iff_eq.1 h.1
  have h2 := h.2
  clear h
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons b l => cases hl
  | cons a l ih =>
    cases y with
    | nil => cases hl
    | cons b m =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
      rw [aux_same.1 h2.1, ih (Nat.succ.inj hl) h2.2]

/-- The negated row has the negated value. -/
private lemma aux_dot_neg (a x : List ℝ) : -- --- CONCL ---
    SpaceEx.dot (a.map FloatOps.neg) x = -SpaceEx.dot a x := by -- --- PROOF ---
  unfold SpaceEx.dot
  induction a generalizing x with
  | nil => simp
  | cons b l ih =>
    cases x with
    | nil => simp
    | cons y m =>
      have h : FloatOps.neg b = -b := rfl
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih, h]
      ring

/-- Adding a row adds its condition. -/
private lemma aux_addRow (x : List ℝ) (row : SpaceEx.Row ℝ) (rows : List (SpaceEx.Row ℝ))
    : -- --- CONCL ---
    (∀ r ∈ SpaceEx.addRow row rows, r.Holds x) ↔ row.Holds x ∧ ∀ r ∈ rows, r.Holds x
    := by -- --- PROOF ---
  induction rows with
  | nil => simp [SpaceEx.addRow]
  | cons q rest ih =>
    simp only [SpaceEx.addRow]
    -- an opposite row, a repeated row or a new one
    split_ifs with h1 h2
    · -- the opposite row: both together are the equality
      simp only [SpaceEx.opposite, Bool.and_eq_true, Bool.not_eq_true'] at h1
      obtain ⟨⟨⟨hq, hr⟩, hb⟩, ha⟩ := h1
      have hb' : q.b = -row.b := aux_same.1 hb
      have ha' := aux_sameList ha
      have key : ({ q with equality := true } : SpaceEx.Row ℝ).Holds x ↔
          row.Holds x ∧ q.Holds x := by
        simp only [SpaceEx.Row.Holds, hq, hr, Bool.false_eq_true, if_false, if_true]
        rw [show SpaceEx.dot q.a x = -SpaceEx.dot row.a x by rw [ha', aux_dot_neg], hb']
        constructor
        · intro h
          exact ⟨by linarith, by linarith⟩
        · intro h
          linarith [h.1, h.2]
      simp only [List.forall_mem_cons, key, and_assoc]
    · -- a repeated row
      -- the row that is there implies the new one
      have himp : q.Holds x → row.Holds x := by
        intro hq
        rcases Bool.or_eq_true_iff.1 h2 with h | h <;>
          simp only [SpaceEx.sameRow, Bool.and_eq_true, beq_iff_eq] at h
        · obtain ⟨⟨he, hb⟩, ha⟩ := h
          simp only [SpaceEx.Row.Holds] at hq ⊢
          rwa [← aux_sameList ha, ← aux_same.1 hb, ← he]
        · obtain ⟨⟨he, hb⟩, ha⟩ := h
          simp only [SpaceEx.Row.Holds, he, if_true] at hq
          simp only [SpaceEx.Row.Holds, ← aux_sameList ha, ← aux_same.1 hb]
          split_ifs
          · exact hq
          · exact hq.le
      simp only [List.forall_mem_cons]
      exact ⟨fun h => ⟨himp h.1, h⟩, fun h => h.2⟩
    · simp only [List.forall_mem_cons, ih]
      exact and_left_comm

/-- A coefficient that a list of distinct variables does not mention is `0`. -/
private lemma aux_sum_single (vars : List ℕ) (i : ℕ) (k : ℝ) (env : ℕ → ℝ) (f : ℕ → ℝ)
    (hn : vars.Nodup) (hi : i ∈ vars) : -- --- CONCL ---
    (vars.map fun v => (if v = i then k else f v) * env v).sum
      = (vars.map fun v => (if v = i then 0 else f v) * env v).sum + k * env i
    := by -- --- PROOF ---
  -- variable by variable
  induction vars with
  | nil => cases hi
  | cons w rest ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    by_cases hw : w = i
    · subst hw
      have : ∀ g : ℕ → ℝ, (rest.map fun v => (if v = w then g v else f v) * env v)
          = rest.map fun v => f v * env v := by
        intro g
        refine List.map_congr_left fun v hv => ?_
        rw [if_neg fun h => hn.1 (by rw [← h]; exact hv)]
      rw [this fun _ => k, this fun _ => 0]
      simp only [if_true]
      ring
    -- another variable comes first
    · have hi' : i ∈ rest := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hw
        · exact h
      rw [ih hn.2 hi', if_neg hw, if_neg hw]
      ring

/-- The row of a split has the value of its terms. -/
private lemma aux_dot_lookup (vars : List ℕ) (env : ℕ → ℝ) (hn : vars.Nodup)
    (a : List (ℕ × ℝ)) (ha : ∀ p ∈ a, p.1 ∈ vars) (hk : (a.map Prod.fst).Nodup) : -- --- CONCL ---
    SpaceEx.dot (vars.map fun v => (a.lookup v).getD zero) (vars.map env)
      = (a.map fun p => p.2 * env p.1).sum := by -- --- PROOF ---
  have h0 : (zero : ℝ) = 0 := rfl
  have hdot : ∀ g : ℕ → ℝ, SpaceEx.dot (vars.map g) (vars.map env)
      = (vars.map fun v => g v * env v).sum := by
    intro g
    unfold SpaceEx.dot
    rw [List.zipWith_map, List.zipWith_self]
  rw [hdot]
  -- term by term
  induction a with
  | nil => simp [h0]
  | cons p rest ih =>
    obtain ⟨i, k⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hk
    have hrest := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)) hk.2
    have hnone : rest.lookup i = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      exact bne_iff_ne.2 fun h => hk.1 (List.mem_map.2 ⟨q, hq, h.symm⟩)
    -- the first term stands in its column
    have hstep : (vars.map fun v => (((i, k) :: rest).lookup v).getD zero * env v)
        = vars.map fun v => (if v = i then k else (rest.lookup v).getD zero) * env v := by
      refine List.map_congr_left fun v _ => ?_
      rw [List.lookup_cons]
      by_cases hv : v = i
      · simp [hv]
      · rw [if_neg hv, show (v == i) = false from beq_false_of_ne hv]
    -- the other terms have no coefficient there
    have hzero : (vars.map fun v => (if v = i then 0 else (rest.lookup v).getD zero) * env v)
        = vars.map fun v => (rest.lookup v).getD zero * env v := by
      refine List.map_congr_left fun v _ => ?_
      by_cases hv : v = i
      · rw [if_pos hv, hv, hnone]
        rfl
      · rw [if_neg hv]
    rw [hstep, aux_sum_single vars i k env _ hn (ha _ List.mem_cons_self), hzero, hrest]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- A variable of the list after adding a term is the new one or one of the list. -/
private lemma aux_mem_addTerm {i j : ℕ} {s : ℝ} {l : List (ℕ × ℝ)}
    (h : j ∈ (ExprData.addTerm i s l).map Prod.fst) : -- --- CONCL ---
    j = i ∨ j ∈ l.map Prod.fst
    := by -- --- PROOF ---
  induction l with
  | nil => simpa [ExprData.addTerm] using h
  | cons q rest ih =>
    obtain ⟨m, t⟩ := q
    simp only [ExprData.addTerm] at h
    split_ifs at h
    · simpa using h
    · exact Or.inr (by simpa using h)
    · simp only [List.map_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- The variables of a list stay ascending when a term is added. -/
private lemma aux_sorted_addTerm (i : ℕ) (s : ℝ) (l : List (ℕ × ℝ))
    (h : (l.map Prod.fst).Pairwise (· < ·)) : -- --- CONCL ---
    ((ExprData.addTerm i s l).map Prod.fst).Pairwise (· < ·) := by -- --- PROOF ---
  induction l with
  | nil => simp [ExprData.addTerm]
  | cons q rest ih =>
    obtain ⟨j, t⟩ := q
    simp only [List.map_cons, List.pairwise_cons] at h
    simp only [ExprData.addTerm]
    split_ifs with h1 h2
    · simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
      refine ⟨fun m hm => ?_, h.1, h.2⟩
      rcases hm with rfl | hm
      · exact h1
      · exact h1.trans (h.1 m hm)
    · simpa only [List.map_cons, List.pairwise_cons] using h
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, ih h.2⟩
      rcases aux_mem_addTerm hm with rfl | hm
      · omega
      · exact h.1 m hm

/-- Adding an expression keeps the variables ascending. -/
private lemma aux_sorted_addAffine (elem : ExprFn → ℝ → Except String ℝ) (e : ExprData ℝ)
    : -- --- CONCL ---
    ∀ (scale : ℝ) (out out' : ExprData.Split ℝ),
      e.addAffineFloat elem scale out = .ok (some out') →
        (out.1.map Prod.fst).Pairwise (· < ·) → (out'.1.map Prod.fst).Pairwise (· < ·)
    := by -- --- PROOF ---
  have number : ∀ (e : ExprData ℝ) (s : ℝ) (o o' : ExprData.Split ℝ),
      ExprData.addNumber elem e s o = .ok (some o') → o'.1 = o.1 := by
    intro e s o o' h
    simp only [ExprData.addNumber, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
        rfl
      · cases h
  -- a number leaves the variables as they are
  induction e with
  | const v => exact fun s o o' h ho => number _ _ _ _ h ▸ ho
  | pow a n _ => exact fun s o o' h ho => number _ _ _ _ h ▸ ho
  | rpow a p _ => exact fun s o o' h ho => number _ _ _ _ h ▸ ho
  | fn f a _ => exact fun s o o' h ho => number _ _ _ _ h ▸ ho
  | var i =>
    intro s o o' h ho
    cases h
    exact aux_sorted_addTerm _ _ _ ho
  | add a b iha ihb | sub a b iha ihb =>
    intro s o o' h ho
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    -- the split of the condition
    split at h
    · cases h
    · split at h
      · rename_i m hm
        exact ihb _ _ _ h (iha _ _ _ hm ho)
      · cases h
  | neg a iha => exact fun s o o' h ho => iha _ _ _ h ho
  -- a product and a quotient recurse into one side
  | mul a b iha ihb =>
    intro s o o' h ho
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · exact ihb _ _ _ h ho
      · split at h
        · cases h
        · split at h
          · exact iha _ _ _ h ho
          · cases h
  | div a b iha _ =>
    intro s o o' h ho
    simp only [ExprData.addAffineFloat, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · exact iha _ _ _ h ho
      · cases h

/-- No variable has two coefficients. -/
private lemma aux_affine_nodup {elem : ExprFn → ℝ → Except String ℝ} (e : ExprData ℝ)
    {out : ExprData.Split ℝ} (h : e.affineFloat elem = .ok (some out)) : -- --- CONCL ---
    (out.1.map Prod.fst).Nodup := by -- --- PROOF ---
  simp only [ExprData.affineFloat, bind, Except.bind] at h
  -- a condition without variables, or a row
  split at h
  · cases h
  · split at h
    · rename_i m hm
      cases h
      have hs := aux_sorted_addAffine elem e _ _ _ hm (by simp)
      exact (hs.imp fun h => Nat.ne_of_lt h).sublist (List.filter_sublist.map _)
    · cases h


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpaceEx.polytopeFloat_mem {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) {vars : List ℕ} (vars_nodup : vars.Nodup)
    (conds : List (SpaceEx.Condition ℝ)) {empty : Bool} {rows : List (SpaceEx.Row ℝ)}
    (h : SpaceEx.polytopeFloat elem vars conds false [] = .ok (some (empty, rows)))
    (env : ℕ → ℝ) : -- --- CONCL ---
    (∀ c ∈ conds, c.HoldsClosed env) ↔
      empty = false ∧ ∀ r ∈ rows, r.Holds (vars.map env) := by -- --- PROOF ---
  -- the rows collected so far stay, one condition after the other
  have main : ∀ (conds : List (SpaceEx.Condition ℝ)) (e0 : Bool) (rows0 : List (SpaceEx.Row ℝ)),
      SpaceEx.polytopeFloat elem vars conds e0 rows0 = .ok (some (empty, rows)) →
        (((∀ c ∈ conds, c.HoldsClosed env) ∧ e0 = false ∧ ∀ r ∈ rows0, r.Holds (vars.map env)) ↔
          empty = false ∧ ∀ r ∈ rows, r.Holds (vars.map env)) := by
    intro conds
    induction conds with
    | nil =>
      intro e0 rows0 h
      cases h
      simp
    -- one condition and then the rest
    | cons c rest ih =>
      intro e0 rows0 h
      simp only [SpaceEx.polytopeFloat, bind, Except.bind] at h
      split at h
      · cases h
      split at h
      swap
      · cases h
      rename_i a k hs
      have hv := ExprData.affineFloat_eval helem c.f hs env
      have hk := aux_affine_nodup c.f hs
      simp only [ExprData.Split.value] at hv hk
      split at h
      · -- a condition without variables
        rename_i ha
        rw [List.isEmpty_iff] at ha
        rw [ha] at hv
        simp only [List.map_nil, List.sum_nil, add_zero] at hv
        have hc : c.HoldsClosed env ↔
            (if c.equality then !SpaceEx.same k zero else !(le k zero)) = false := by
          unfold SpaceEx.Condition.HoldsClosed
          rw [hv]
          split_ifs
          · rw [Bool.not_eq_false', aux_same]
            rfl
          · rw [Bool.not_eq_false']
            exact (decide_eq_true_iff (p := k ≤ 0)).symm
        rw [← ih _ _ h, List.forall_mem_cons, hc, Bool.or_eq_false_iff]
        tauto
      -- an affine condition with variables
      · split at h
        swap
        · cases h
        rename_i ha
        have hmem : ∀ p ∈ a, p.1 ∈ vars := fun p hp => by
          simpa using List.all_eq_true.1 ha p hp
        -- the condition is its row
        have hc : c.HoldsClosed env ↔
            (⟨vars.map fun v => (a.lookup v).getD zero,
              if SpaceEx.same k zero then zero else FloatOps.neg k,
              c.equality⟩ : SpaceEx.Row ℝ).Holds (vars.map env) := by
          have hb : (if SpaceEx.same k zero then (zero : ℝ) else FloatOps.neg k) = -k := by
            split_ifs with h0
            · rw [aux_same.1 h0]
              change (0 : ℝ) = -0
              rw [neg_zero]
            · rfl
          unfold SpaceEx.Condition.HoldsClosed SpaceEx.Row.Holds
          rw [hv, aux_dot_lookup vars env vars_nodup a hmem hk, hb]
          split_ifs
          · constructor <;> intro <;> linarith
          · constructor <;> intro <;> linarith
        rw [← ih _ _ h, aux_addRow, List.forall_mem_cons, hc]
        tauto
  rw [← main conds false [] h]
  simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

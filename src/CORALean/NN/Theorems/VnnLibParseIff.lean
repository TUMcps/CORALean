module

public import CORALean.Global.Float.Instances.Real.Theorems.Basic
public import CORALean.NN.Definitions.VnnLibCase
public import CORALean.NN.Operations.VnnLibParse
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cases of a VNN-LIB file are its assertions

If `VnnLib.parse` accepts the text of a VNN-LIB file, a point of inputs and outputs is of one
of the cases exactly if it satisfies every assertion of the text. Over `ℝ`: at float scalars the
numbers of the text and the bounds are rounded. How the text is split into statements is the
definition `VnnLib.step_read`; the strict comparisons are read as the closed ones.

## Inputs
* `text` – the text of the file
* `n` – number of inputs, `none` for that declared
* `m` – number of outputs, `none` for that declared
* `P` – the property

## Hypotheses
* `h` – the text is accepted

## Conclusion
* the point is of one of the cases iff every assertion holds at it
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The parts of a computation that succeeds. -/
private theorem aux_ex_bind {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- The value of a linear form. -/
private noncomputable def VnnLib.Linear.aux_eval (z : Bool × ℕ → ℝ) (L : VnnLib.Linear ℝ) : ℝ :=
  (L.terms.map fun t => t.2 * z t.1).sum + L.constant

/-- The value of a product. -/
private theorem aux_product_eval (z : Bool × ℕ → ℝ) (ps : List (VnnLib.Linear ℝ)) (f : ℝ)
    (out : VnnLib.Linear ℝ) (v : Option (VnnLib.Linear ℝ)) (o : VnnLib.Linear ℝ)
    (h : VnnLib.Linear.step_product f out v ps = .ok o) : -- --- CONCL ---
    o.aux_eval z = out.aux_eval z
      + f * (v.elim 1 (·.aux_eval z)) * (ps.map (·.aux_eval z)).prod := by -- --- PROOF ---
  induction ps generalizing f v with
  | nil =>
    cases v with
    | none =>
      simp only [VnnLib.Linear.step_product, pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp [VnnLib.Linear.aux_eval]; ring
    -- the one factor with variables, times the constants
    | some w =>
      simp only [VnnLib.Linear.step_product, pure, Except.pure, Except.ok.injEq] at h
      subst h
      -- the factor goes out of the sum
      have : ∀ l : List ((Bool × ℕ) × ℝ), (l.map fun t => f * t.2 * z t.1).sum
          = f * (l.map fun t => t.2 * z t.1).sum := by
        intro l; rw [← List.sum_map_mul_left]; congr 1; exact List.map_congr_left fun a _ => by ring
      have hm : ∀ a b : ℝ, mulUp a b = a * b := fun _ _ => rfl
      simp only [VnnLib.Linear.aux_eval, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, hm, addUp_real, this, Option.elim, List.map_nil, List.prod_nil]
      ring
  | cons p ps ih =>
    rw [VnnLib.Linear.step_product] at h
    split_ifs at h with h1 h2
    rotate_left
    · rw [ih _ _ h, List.map_cons, List.prod_cons]
      have : v = none := by simpa using h2
      subst this; simp [Option.elim]; ring
    · rw [ih _ _ h, List.map_cons, List.prod_cons]
      have : p.aux_eval z = p.constant := by simp [VnnLib.Linear.aux_eval, List.isEmpty_iff.mp h1]
      have hm : (mulUp f p.constant : ℝ) = f * p.constant := rfl
      rw [this, hm]; ring

/-- The value of the form of an atom. -/
private theorem aux_atom_linear (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) (s : String) (f : ℝ)
    (out o : VnnLib.Linear ℝ)
    (h : (VnnLib.Tree.atom s).step_linear R f out = .ok o) : -- --- CONCL ---
    o.aux_eval z = out.aux_eval z + f * (VnnLib.Tree.atom s).value R z := by -- --- PROOF ---
  have hm : ∀ a b : ℝ, mulUp a b = a * b := fun _ _ => rfl
  unfold VnnLib.Tree.step_linear at h
  unfold VnnLib.Tree.value
  cases hn : R.num s with
  | some v =>
    simp only [hn, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; simp only [VnnLib.Linear.aux_eval, hm, addUp_real]; ring
  | none =>
    cases hv : R.var s with
    | some x =>
      simp only [hn, hv, pure, Except.pure, Except.ok.injEq] at h ⊢
      subst h; simp [VnnLib.Linear.aux_eval]; ring
    | none => simp only [hn, hv] at h; cases h

/-- The value of a difference with at least two terms. -/
private theorem aux_value_minus (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) (u : VnnLib.Tree)
    (us : List VnnLib.Tree) (hne : us ≠ []) :
    VnnLib.Tree.value R z (.list (.atom "-" :: u :: us))
      = u.value R z - (VnnLib.Tree.values R z us).sum := by
  cases us with
  | nil => exact (hne rfl).elim
  | cons a b => simp only [VnnLib.Tree.value]

set_option maxHeartbeats 200000 in -- three theorems by one recursion, five shapes of a term
mutual
/-- The value of the form of a term is the value of the term. -/
private theorem aux_linear_eval (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (t : VnnLib.Tree) (f : ℝ) (out o : VnnLib.Linear ℝ), t.step_linear R f out = .ok o →
      o.aux_eval z = out.aux_eval z + f * t.value R z
  | .atom s, f, out, o, h => aux_atom_linear R z s f out o h
  | .list ts, f, out, o, h => by
    unfold VnnLib.Tree.step_linear at h
    split at h
    · rename_i he; cases he
    -- a product, a sum, a negation, a difference, and no term
    · rename_i f out _ _ _ us he; cases he
      obtain ⟨ps, h1, h2⟩ := aux_ex_bind h
      rw [aux_product_eval z _ _ _ _ _ h2, aux_linears_eval R z us ps h1]; simp [VnnLib.Tree.value]
    · rename_i f out _ _ _ u us he; cases he
      obtain ⟨p, h1, h2⟩ := aux_ex_bind h
      rw [aux_linearSum_eval R z us f p o h2, aux_linear_eval R z u f out p h1]
      simp [VnnLib.Tree.value, VnnLib.Tree.values]; ring
    · rename_i f out _ _ _ u he; cases he
      rw [aux_linear_eval R z u _ out o h]; simp only [VnnLib.Tree.value]
      change _ + (-f) * _ = _; ring
    · rename_i f out _ _ _ u us hne he; cases he
      obtain ⟨p, h1, h2⟩ := aux_ex_bind h
      rw [aux_linearSum_eval R z us _ p o h2, aux_linear_eval R z u f out p h1]
      rw [aux_value_minus R z u us hne]; change _ + (-f) * _ = _; ring
    · cases h

/-- The same for a sum of terms. -/
private theorem aux_linearSum_eval (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (ts : List VnnLib.Tree) (f : ℝ) (out o : VnnLib.Linear ℝ),
      VnnLib.Tree.step_linearSum R ts f out = .ok o →
      o.aux_eval z = out.aux_eval z + f * (VnnLib.Tree.values R z ts).sum
  | [], f, out, o, h => by
    rw [VnnLib.Tree.step_linearSum] at h; cases h; simp [VnnLib.Tree.values]
  | t :: ts, f, out, o, h => by
    unfold VnnLib.Tree.step_linearSum at h
    obtain ⟨p, h1, h2⟩ := aux_ex_bind h
    rw [aux_linearSum_eval R z ts f p o h2, aux_linear_eval R z t f out p h1, VnnLib.Tree.values,
      List.sum_cons]
    ring

/-- The same for each term of a list. -/
private theorem aux_linears_eval (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (ts : List VnnLib.Tree) (ps : List (VnnLib.Linear ℝ)),
      VnnLib.Tree.step_linears R ts = .ok ps →
      ps.map (·.aux_eval z) = VnnLib.Tree.values R z ts
  | [], ps, h => by
    rw [VnnLib.Tree.step_linears] at h; cases h; simp [VnnLib.Tree.values]
  | t :: ts, ps, h => by
    unfold VnnLib.Tree.step_linears at h
    obtain ⟨p, h1, h2⟩ := aux_ex_bind h
    obtain ⟨qs, h3, h4⟩ := aux_ex_bind h2
    simp only [pure, Except.pure, Except.ok.injEq] at h4; subst h4
    have := aux_linear_eval R z t _ _ p h1
    rw [List.map_cons, aux_linears_eval R z ts qs h3, this]
    have h1' : (one : ℝ) = 1 := rfl
    have h0 : (zero : ℝ) = 0 := rfl
    simp [VnnLib.Linear.aux_eval, VnnLib.Tree.values, h1', h0]
end

/-- The value of a constraint. -/
private noncomputable def VnnLib.Atom.aux_eval (z : Bool × ℕ → ℝ) (a : VnnLib.Atom ℝ) : ℝ :=
  (a.row.map fun t => t.2 * z (a.output, t.1)).sum + a.constant

/-- Adding neighbours keeps the value. -/
private theorem aux_mergeRow_sum (g : ℕ → ℝ) (l : List (ℕ × ℝ)) : -- --- CONCL ---
    ((VnnLib.step_mergeRow l).map fun t => t.2 * g t.1).sum
      = (l.map fun t => t.2 * g t.1).sum := by -- --- PROOF ---
  induction l using VnnLib.step_mergeRow.induct with
  | case1 => simp [VnnLib.step_mergeRow]
  | case2 t => simp [VnnLib.step_mergeRow]
  | case3 t u ts h ih => rw [VnnLib.step_mergeRow, if_pos h, ih]; simp [h]; ring
  | case4 t u ts h ih => rw [VnnLib.step_mergeRow, if_neg h, List.map_cons, List.sum_cons, ih]; simp

/-- Dropping zeros keeps the value. -/
private theorem aux_filter_sum (g : ℕ → ℝ) (l : List (ℕ × ℝ)) : -- --- CONCL ---
    ((l.filter fun u => !VnnLib.step_isZero u.2).map fun t => t.2 * g t.1).sum
      = (l.map fun t => t.2 * g t.1).sum := by -- --- PROOF ---
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp [ih]
    · have : t.2 = 0 := by
        have h' : VnnLib.step_isZero t.2 = true := by simpa using h
        have h2 : decide (t.2 ≤ 0) = true ∧ decide ((0:ℝ) ≤ t.2) = true := by
          unfold VnnLib.step_isZero at h'
          exact Bool.and_eq_true_iff.mp h'
        exact le_antisymm (of_decide_eq_true h2.1) (of_decide_eq_true h2.2)
      simp [ih, this]

/-- The constraint of a form has its value. -/
private theorem aux_atom_eval (z : Bool × ℕ → ℝ) (L : VnnLib.Linear ℝ) (a : VnnLib.Atom ℝ)
    (h : L.step_atom = .ok a) : -- --- CONCL ---
    a.aux_eval z = L.aux_eval z := by -- --- PROOF ---
  unfold VnnLib.Linear.step_atom at h
  split at h
  · cases h
  · rename_i t ts hL
    split_ifs at h with hs
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold VnnLib.Atom.aux_eval VnnLib.Linear.aux_eval
    simp only
    rw [aux_filter_sum (fun i => z (t.1.1, i)), aux_mergeRow_sum (fun i => z (t.1.1, i)),
      ((List.mergeSort_perm _ _).map _).sum_eq, List.map_map]
    congr 2
    refine List.map_congr_left fun u hu => ?_
    have : u.1.1 = t.1.1 := by
      rw [hL] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rfl
      · simpa using List.all_eq_true.mp hs u hu
    simp [← this]

/-- One of the intersections holds. -/
private def VnnLib.aux_UnionHolds (z : Bool × ℕ → ℝ) (u : VnnLib.Conjuncts ℝ) : Prop :=
  ∃ c ∈ u, ∀ a ∈ c, a.aux_eval z ≤ 0

/-- The value of one constraint of a comparison. -/
private theorem aux_side_eval (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) (f : ℝ) (a b : VnnLib.Tree)
    (o : VnnLib.Atom ℝ)
    (h : (do (← b.step_linear R (neg f) (← a.step_linear R f ⟨[], zero⟩)).step_atom :
      Except String _) = .ok o) : -- --- CONCL ---
    o.aux_eval z = f * (a.value R z - b.value R z) := by -- --- PROOF ---
  obtain ⟨p, h1, h2⟩ := aux_ex_bind h
  obtain ⟨q, h3, h4⟩ := aux_ex_bind h2
  rw [aux_atom_eval z q o h4, aux_linear_eval R z b _ p q h3, aux_linear_eval R z a _ _ p h1]
  have h0 : (zero : ℝ) = 0 := rfl
  have hn : (neg f : ℝ) = -f := rfl
  simp [VnnLib.Linear.aux_eval, h0, hn]; ring

/-- The constraints of a comparison hold iff the comparison does. -/
private theorem aux_comparison_iff (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) (op : String)
    (a b : VnnLib.Tree) (c : List (VnnLib.Atom ℝ))
    (h : VnnLib.step_comparison R op a b = .ok c) : -- --- CONCL ---
    (∀ o ∈ c, o.aux_eval z ≤ 0) ↔
      (VnnLib.Tree.list [.atom op, a, b]).Holds R z := by -- --- PROOF ---
  have h1 : (one : ℝ) = 1 := rfl
  have hn : (neg (1:ℝ) : ℝ) = -1 := rfl
  unfold VnnLib.step_comparison at h
  simp only at h
  split at h
  -- `<=` and `<`, `>=` and `>`, `=`
  · obtain ⟨o, h2, h3⟩ := aux_ex_bind h
    cases h3; have := aux_side_eval R z _ a b o h2
    simp [VnnLib.Tree.Holds, this, h1]
  · obtain ⟨o, h2, h3⟩ := aux_ex_bind h
    cases h3; have := aux_side_eval R z _ a b o h2
    simp [VnnLib.Tree.Holds, this, h1]
  · obtain ⟨o, h2, h3⟩ := aux_ex_bind h
    cases h3; have := aux_side_eval R z _ a b o h2
    simp [VnnLib.Tree.Holds, this, h1, hn]
  · obtain ⟨o, h2, h3⟩ := aux_ex_bind h
    cases h3; have := aux_side_eval R z _ a b o h2
    simp [VnnLib.Tree.Holds, this, h1, hn]
  · obtain ⟨o, h2, h3⟩ := aux_ex_bind h
    obtain ⟨p, h4, h5⟩ := aux_ex_bind h3
    cases h5; have e1 := aux_side_eval R z _ a b o h2; have e2 := aux_side_eval R z _ a b p h4
    simp [VnnLib.Tree.Holds, e1, e2, h1, hn, le_antisymm_iff]
  · cases h

mutual
/-- The normal form holds iff the formula does. -/
private theorem aux_dnf_iff (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (t : VnnLib.Tree) (u : VnnLib.Conjuncts ℝ), t.step_dnf R = .ok u →
      (VnnLib.aux_UnionHolds z u ↔ t.Holds R z)
  | .atom s, u, h => by unfold VnnLib.Tree.step_dnf at h; cases h
  | .list ts, u, h => by
    unfold VnnLib.Tree.step_dnf at h
    split at h
    · rename_i us he; cases he
      rw [aux_dnfAll_iff R z us u h]; simp [VnnLib.Tree.Holds]
    · rename_i us he; cases he
      rw [aux_dnfAny_iff R z us u h]; simp [VnnLib.Tree.Holds]
    · rename_i op a b _ _ he; cases he
      obtain ⟨c, h1, h2⟩ := aux_ex_bind h
      cases h2
      rw [← aux_comparison_iff R z op a b c h1]; simp [VnnLib.aux_UnionHolds]
    · cases h

/-- The same for a conjunction. -/
private theorem aux_dnfAll_iff (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (ts : List VnnLib.Tree) (u : VnnLib.Conjuncts ℝ), VnnLib.Tree.step_dnfAll R ts = .ok u →
      (VnnLib.aux_UnionHolds z u ↔ VnnLib.Tree.HoldsAll R z ts)
  | [], u, h => by
    rw [VnnLib.Tree.step_dnfAll] at h; cases h; simp [VnnLib.aux_UnionHolds, VnnLib.Tree.HoldsAll]
  | t :: ts, u, h => by
    unfold VnnLib.Tree.step_dnfAll at h
    obtain ⟨p, h1, h2⟩ := aux_ex_bind h
    obtain ⟨q, h3, h4⟩ := aux_ex_bind h2
    cases h4
    rw [VnnLib.Tree.HoldsAll, ← aux_dnf_iff R z t p h1, ← aux_dnfAll_iff R z ts q h3]
    simp only [VnnLib.aux_UnionHolds, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, e, he, rfl⟩, H⟩
      exact ⟨⟨c, hc, fun a ha => H a (List.mem_append_left _ ha)⟩,
        ⟨e, he, fun a ha => H a (List.mem_append_right _ ha)⟩⟩
    · rintro ⟨⟨c, hc, H1⟩, ⟨e, he, H2⟩⟩
      exact ⟨_, ⟨c, hc, e, he, rfl⟩, fun a ha => (List.mem_append.mp ha).elim (H1 a) (H2 a)⟩

/-- The same for a disjunction. -/
private theorem aux_dnfAny_iff (R : VnnLib.Reading ℝ) (z : Bool × ℕ → ℝ) :
    ∀ (ts : List VnnLib.Tree) (u : VnnLib.Conjuncts ℝ), VnnLib.Tree.step_dnfAny R ts = .ok u →
      (VnnLib.aux_UnionHolds z u ↔ VnnLib.Tree.HoldsAny R z ts)
  | [], u, h => by
    rw [VnnLib.Tree.step_dnfAny] at h; cases h; simp [VnnLib.aux_UnionHolds, VnnLib.Tree.HoldsAny]
  | t :: ts, u, h => by
    unfold VnnLib.Tree.step_dnfAny at h
    obtain ⟨p, h1, h2⟩ := aux_ex_bind h
    obtain ⟨q, h3, h4⟩ := aux_ex_bind h2
    cases h4
    rw [VnnLib.Tree.HoldsAny, ← aux_dnf_iff R z t p h1, ← aux_dnfAny_iff R z ts q h3]
    simp only [VnnLib.aux_UnionHolds, List.mem_append, or_and_right, exists_or]
end

/-- The point is of the conjunct that is being filled. -/
private def VnnLib.aux_Draft (x y : ℕ → ℝ) (c : VnnLib.Filling ℝ) : Prop :=
  c.1.ContainsInputs x ∧ ∀ r ∈ c.2, VnnLib.dot y r.1 ≤ r.2

/-- A new lower bound of one input. -/
private theorem aux_modify_lo (l : List (Option ℝ)) (i : ℕ) (hi : i < l.length) (b : ℝ)
    (x : ℕ → ℝ) : -- --- CONCL ---
    (∀ k v, (l.modify i fun v => some (v.elim b fun w => max w b))[k]? = some (some v) → v ≤ x k) ↔
      (∀ k v, l[k]? = some (some v) → v ≤ x k) ∧ b ≤ x i := by -- --- PROOF ---
  simp only [List.getElem?_modify]
  constructor
  -- the old bound and the new one from the changed list
  · intro H
    have hb : ∀ o, l[i]? = some o → (o.elim b fun w => max w b) ≤ x i := by
      intro o ho; exact H i _ (by simp [ho])
    obtain ⟨o, ho⟩ : ∃ o, l[i]? = some o := ⟨l[i], by simp [hi]⟩
    refine ⟨fun k v hk => ?_, ?_⟩
    · by_cases hki : i = k
      · subst hki; have := hb _ hk; exact le_trans (le_max_left _ _) this
      · exact H k v (by simp [hki, hk])
    · have := hb _ ho
      cases o with
      | none => exact this
      | some w => exact le_trans (le_max_right _ _) this
  -- and back
  · rintro ⟨H, hb⟩ k v hk
    by_cases hki : i = k
    · subst hki
      cases ho : l[i]? with
      | none => simp [ho] at hk
      | some o =>
        simp only [ho, if_true, Option.map_eq_map, Option.map_some, Option.some.injEq] at hk
        subst hk
        cases o with
        | none => exact hb
        | some w => exact max_le (H i w ho) hb
    · exact H k v (by simpa [hki] using hk)

/-- A new upper bound of one input. -/
private theorem aux_modify_hi (l : List (Option ℝ)) (i : ℕ) (hi : i < l.length) (b : ℝ)
    (x : ℕ → ℝ) : -- --- CONCL ---
    (∀ k v, (l.modify i fun v => some (v.elim b fun w => min w b))[k]? = some (some v) → x k ≤ v) ↔
      (∀ k v, l[k]? = some (some v) → x k ≤ v) ∧ x i ≤ b := by -- --- PROOF ---
  simp only [List.getElem?_modify]
  constructor
  -- the old bound and the new one from the changed list
  · intro H
    have hb : ∀ o, l[i]? = some o → x i ≤ (o.elim b fun w => min w b) := by
      intro o ho; exact H i _ (by simp [ho])
    obtain ⟨o, ho⟩ : ∃ o, l[i]? = some o := ⟨l[i], by simp [hi]⟩
    refine ⟨fun k v hk => ?_, ?_⟩
    · by_cases hki : i = k
      · subst hki; have := hb _ hk; exact le_trans this (min_le_left _ _)
      · exact H k v (by simp [hki, hk])
    · have := hb _ ho
      cases o with
      | none => exact this
      | some w => exact le_trans this (min_le_right _ _)
  -- and back
  · rintro ⟨H, hb⟩ k v hk
    by_cases hki : i = k
    · subst hki
      cases ho : l[i]? with
      | none => simp [ho] at hk
      | some o =>
        simp only [ho, if_true, Option.map_eq_map, Option.map_some, Option.some.injEq] at hk
        subst hk
        cases o with
        | none => exact hb
        | some w => exact le_min (H i w ho) hb
    · exact H k v (by simpa [hki] using hk)

/-- The variables of the inputs `x` and the outputs `y`. -/
private def VnnLib.aux_point (x y : ℕ → ℝ) (v : Bool × ℕ) : ℝ := if v.1 then y v.2 else x v.2

/-- One more constraint. -/
private theorem aux_add_iff (n m : ℕ) (x y : ℕ → ℝ) (c d : VnnLib.Filling ℝ)
    (a : VnnLib.Atom ℝ) (hlo : c.1.lo.length = n) (hhi : c.1.hi.length = n)
    (h : VnnLib.Case.step_add n m c a = .ok d) : -- --- CONCL ---
    d.1.lo.length = n ∧ d.1.hi.length = n ∧ d.1.polytopes = c.1.polytopes ∧
      (VnnLib.aux_Draft x y d ↔
        VnnLib.aux_Draft x y c ∧ a.aux_eval (VnnLib.aux_point x y) ≤ 0) := by -- --- PROOF ---
  have hz : (zero : ℝ) = 0 := rfl
  have hn : ∀ u : ℝ, (neg u : ℝ) = -u := fun _ => rfl
  have hle : ∀ u v : ℝ, (FloatOps.le u v = true) ↔ u ≤ v := fun u v => decide_eq_true_iff
  have hdiv : ∀ u v : ℝ, (divUp u v : ℝ) = u / v := fun _ _ => rfl
  unfold VnnLib.Case.step_add at h
  split_ifs at h with h1 h2 h2
  -- a row of the outputs
  · cases h
    refine ⟨hlo, hhi, rfl, ?_⟩
    have : a.aux_eval (VnnLib.aux_point x y) = VnnLib.dot y a.row + a.constant := by
      simp [VnnLib.Atom.aux_eval, VnnLib.dot, VnnLib.aux_point, h1]
    rw [this]
    simp only [VnnLib.aux_Draft, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
      addUp_real, hz, hn, zero_add, and_assoc]
    constructor
    · rintro ⟨A, B, C⟩; exact ⟨A, B, by linarith⟩
    · rintro ⟨A, B, C⟩; exact ⟨A, B, by linarith⟩
  · have ev : a.aux_eval (VnnLib.aux_point x y) = VnnLib.dot x a.row + a.constant := by
      simp [VnnLib.Atom.aux_eval, VnnLib.dot, VnnLib.aux_point, h1]
    split at h
    -- a bound of one input
    · rename_i i s hrow
      have hin : i < n := by
        have := h2; simp [hrow] at this; exact this
      have ev' : a.aux_eval (VnnLib.aux_point x y) = s * x i + a.constant := by
        rw [ev, hrow]; simp [VnnLib.dot]
      split_ifs at h with h3 h4
      -- a negative coefficient: a lower bound
      · cases h
        have hs0 : s ≠ 0 := by
          rintro rfl; exact h3 (by simp [VnnLib.step_isZero, hz, hle])
        have hs : s < 0 := lt_of_le_of_ne ((hle _ _).mp h4) hs0
        refine ⟨by simpa using hlo, hhi, rfl, ?_⟩
        have key := aux_modify_lo c.1.lo i (hlo ▸ hin) (0 - a.constant / s) x
        have hb : addUp (zero : ℝ) (neg (divUp a.constant s)) = 0 - a.constant / s := by
          rw [addUp_real, hn, hdiv, hz]; ring
        have hmax : ∀ u v : ℝ, FloatOps.maximum u v = max u v := fun _ _ => rfl
        simp only [VnnLib.aux_Draft, VnnLib.Case.ContainsInputs, hb, hmax]
        rw [key, ev']
        have : 0 - a.constant / s ≤ x i ↔ s * x i + a.constant ≤ 0 := by
          rw [zero_sub, neg_le, le_div_iff_of_neg hs]
          constructor <;> intro H <;> nlinarith
        rw [this]; tauto
      -- a positive one: an upper bound
      · cases h
        have hs : 0 < s := by
          by_contra hc; exact h4 ((hle _ _).mpr (not_lt.mp hc))
        refine ⟨hlo, by simpa using hhi, rfl, ?_⟩
        -- the bound of the text is the bound of the input
        have key := aux_modify_hi c.1.hi i (hhi ▸ hin) (0 - a.constant / s) x
        have hb : addUp (zero : ℝ) (neg (divUp a.constant s)) = 0 - a.constant / s := by
          rw [addUp_real, hn, hdiv, hz]; ring
        have hmin : ∀ u v : ℝ, FloatOps.minimum u v = min u v := fun _ _ => rfl
        simp only [VnnLib.aux_Draft, VnnLib.Case.ContainsInputs, hb, hmin]
        rw [key, ev']
        have : x i ≤ 0 - a.constant / s ↔ s * x i + a.constant ≤ 0 := by
          rw [zero_sub, le_neg, div_le_iff₀ hs]
          constructor <;> intro H <;> nlinarith
        rw [this]; tauto
    -- a relation of several inputs
    · cases h
      refine ⟨hlo, hhi, rfl, ?_⟩
      rw [ev]
      simp only [VnnLib.aux_Draft, VnnLib.Case.ContainsInputs, List.mem_append,
        List.mem_singleton, or_imp,
        forall_and, forall_eq]
      tauto

/-- All constraints of a conjunct. -/
private theorem aux_addAll_iff (n m : ℕ) (x y : ℕ → ℝ)
    (as : List (VnnLib.Atom ℝ)) : -- --- CONCL ---
    ∀ (c d : VnnLib.Filling ℝ), c.1.lo.length = n → c.1.hi.length = n →
      VnnLib.Case.step_addAll n m c as = .ok d →
      (d.1.polytopes = c.1.polytopes ∧ (VnnLib.aux_Draft x y d ↔
        VnnLib.aux_Draft x y c ∧
          ∀ a ∈ as, a.aux_eval (VnnLib.aux_point x y) ≤ 0)) := by -- --- PROOF ---
  induction as with
  | nil => intro c d _ _ h; cases h; simp
  | cons a as ih =>
    intro c d h1 h2 h
    obtain ⟨e, h3, h4⟩ := aux_ex_bind h
    obtain ⟨g1, g2, g3, g4⟩ := aux_add_iff n m x y c e a h1 h2 h3
    obtain ⟨k1, k2⟩ := ih e d g1 g2 h4
    refine ⟨k1.trans g3, ?_⟩
    rw [k2, g4]; simp [and_assoc]

/-- Equal lists are equal entry by entry. -/
private theorem aux_sameList_forall₂ {α : Type} (eq : α → α → Bool) (l r : List α)
    (h : VnnLib.step_sameList eq l r = true) : -- --- CONCL ---
    List.Forall₂ (fun a b => eq a b = true) l r := by -- --- PROOF ---
  induction l generalizing r with
  | nil => cases r with
    | nil => exact .nil
    | cons => cases h
  | cons a as ih => cases r with
    | nil => cases h
    | cons b bs =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact .cons h1 (ih bs h2)

/-- Equal numbers over `ℝ`. -/
private theorem aux_same_eq (a b : ℝ) (h : VnnLib.step_same a b = true) : a = b := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2)

/-- Equal bounds. -/
private theorem aux_sameBounds_eq (l r : List (Option ℝ))
    (h : VnnLib.step_sameList VnnLib.step_sameBound l r = true) : l = r := by
  refine List.forall₂_eq_eq_eq ▸ (aux_sameList_forall₂ _ l r h).imp fun a b hab => ?_
  cases a <;> cases b <;> simp_all [VnnLib.step_sameBound]
  exact aux_same_eq _ _ hab

/-- Cases of the same inputs hold the same inputs. -/
private theorem aux_sameSet_inBox (c d : VnnLib.Case ℝ) (x : ℕ → ℝ)
    (h : c.step_sameSet d = true) : -- --- CONCL ---
    c.ContainsInputs x ↔ d.ContainsInputs x := by -- --- PROOF ---
  obtain ⟨h', h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
  have key : List.Forall₂ (fun a b : VnnLib.Atom ℝ => a.row = b.row ∧ a.constant = b.constant)
      c.relations d.relations := by
    refine (aux_sameList_forall₂ _ _ _ h3).imp fun a b hab => ?_
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.mp hab
    refine ⟨?_, aux_same_eq _ _ g2⟩
    refine List.forall₂_eq_eq_eq ▸ (aux_sameList_forall₂ _ _ _ g1).imp fun s t hst => ?_
    obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.mp hst
    exact Prod.ext (by simpa using k1) (aux_same_eq _ _ k2)
  have rel : (∀ r ∈ c.relations, VnnLib.dot x r.row + r.constant ≤ 0) ↔
      ∀ r ∈ d.relations, VnnLib.dot x r.row + r.constant ≤ 0 := by
    generalize c.relations = l, d.relations = r at key
    induction key with
    | nil => simp
    | cons hab _ ih => simp only [List.mem_cons, forall_eq_or_imp, hab.1, hab.2, ih]
  unfold VnnLib.Case.ContainsInputs
  rw [aux_sameBounds_eq _ _ h1, aux_sameBounds_eq _ _ h2, rel]

/-- One more conjunct among the cases. -/
private theorem aux_insert_iff (x y : ℕ → ℝ) (c : VnnLib.Case ℝ) (p : VnnLib.Rows ℝ)
    (ds : List (VnnLib.Case ℝ)) : -- --- CONCL ---
    (∃ d ∈ VnnLib.step_insert c p ds, d.Contains x y) ↔
      (∃ d ∈ ds, d.Contains x y) ∨ VnnLib.aux_Draft x y (c, p) := by -- --- PROOF ---
  induction ds with
  | nil =>
    simp [VnnLib.step_insert, VnnLib.Case.Contains, VnnLib.aux_Draft, VnnLib.Case.ContainsInputs]
  | cons d ds ih =>
    rw [VnnLib.step_insert]
    split_ifs with h
    · have hb := aux_sameSet_inBox d c x h
      have : ({ d with polytopes := d.polytopes ++ [p] } : VnnLib.Case ℝ).Contains x y ↔
          d.Contains x y ∨ VnnLib.aux_Draft x y (c, p) := by
        have e : ({ d with polytopes := d.polytopes ++ [p] } : VnnLib.Case ℝ).ContainsInputs x ↔
            d.ContainsInputs x := Iff.rfl
        simp only [VnnLib.Case.Contains, VnnLib.aux_Draft, e, ← hb, List.mem_append,
          List.mem_singleton,
          or_and_right, exists_or, exists_eq_left, and_or_left]
      simp only [List.mem_cons, exists_eq_or_imp, this]; exact or_right_comm
    · simp only [List.mem_cons, exists_eq_or_imp, ih]; exact or_assoc.symm

/-- The cases hold the points of the conjuncts. -/
private theorem aux_casesOf_iff (b : Bool) (n m : ℕ) (x y : ℕ → ℝ)
    (u : VnnLib.Conjuncts ℝ) : -- --- CONCL ---
    ∀ (out P : List (VnnLib.Case ℝ)), VnnLib.step_casesOf b n m u out = .ok P →
      ((∃ c ∈ P, c.Contains x y) ↔
        (∃ c ∈ out, c.Contains x y) ∨
          VnnLib.aux_UnionHolds (VnnLib.aux_point x y) u) := by -- --- PROOF ---
  induction u with
  | nil => intro out P h; cases h; simp [VnnLib.aux_UnionHolds]
  | cons c cs ih =>
    intro out P h
    obtain ⟨d, h1, h2⟩ := aux_ex_bind h
    simp only at h2
    split_ifs at h2
    all_goals try
      exact absurd h2 (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    have h2' : VnnLib.step_casesOf b n m cs (VnnLib.step_insert d.1 d.2 out) = .ok P := h2
    obtain ⟨_, g⟩ := aux_addAll_iff n m x y c _ d (by simp) (by simp) h1
    rw [ih _ P h2', aux_insert_iff, g]
    have e0 : VnnLib.aux_Draft x y ((⟨List.replicate n none, List.replicate n none, [], []⟩, []) :
        VnnLib.Filling ℝ) := by
      simp [VnnLib.aux_Draft, VnnLib.Case.ContainsInputs, List.getElem?_replicate]
    simp only [e0, true_and, VnnLib.aux_UnionHolds, List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- The conjuncts hold iff every assertion does. -/
private theorem aux_conjuncts_iff (z : Bool × ℕ → ℝ)
    (ss : List (VnnLib.Declarations × VnnLib.Tree)) : -- --- CONCL ---
    ∀ u, VnnLib.step_conjuncts (𝕋 := ℝ) (fun q => some (q : ℝ)) ss = .ok u →
      (VnnLib.aux_UnionHolds z u ↔
        ∀ s ∈ ss, s.2.Holds (s.1.step_reading fun q => some (q : ℝ)) z) := by -- --- PROOF ---
  induction ss with
  | nil => intro u h; cases h; simp [VnnLib.aux_UnionHolds]
  | cons s ss ih =>
    intro u h
    obtain ⟨p, h1, h2⟩ := aux_ex_bind h
    obtain ⟨q, h3, h4⟩ := aux_ex_bind h2
    cases h4
    rw [List.forall_mem_cons, ← aux_dnf_iff _ z s.2 p h1, ← ih q h3]
    simp only [VnnLib.aux_UnionHolds, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, e, he, rfl⟩, H⟩
      exact ⟨⟨c, hc, fun a ha => H a (List.mem_append_left _ ha)⟩,
        ⟨e, he, fun a ha => H a (List.mem_append_right _ ha)⟩⟩
    · rintro ⟨⟨c, hc, H1⟩, ⟨e, he, H2⟩⟩
      exact ⟨_, ⟨c, hc, e, he, rfl⟩, fun a ha => (List.mem_append.mp ha).elim (H1 a) (H2 a)⟩


-- =======================================  MAIN THEOREM  ======================================= --

/-- The cases of an accepted VNN-LIB text hold exactly the points at which its assertions hold. -/
theorem VnnLib.parse_iff (text : String) (n m : Option ℕ) (P : VnnLib.Property ℝ)
    (h : VnnLib.parse (fun q => some (q : ℝ)) text n m = .ok P) : -- --- CONCL ---
    ∃ r, VnnLib.step_read text = .ok r ∧ ∀ x y : ℕ → ℝ,
      (∃ c ∈ P.cases, c.Contains x y) ↔
        ∀ s ∈ r.2, s.2.Holds (s.1.step_reading fun q => some (q : ℝ))
          fun v => if v.1 then y v.2 else x v.2 := by -- --- PROOF ---
  obtain ⟨r, h1, h2⟩ := aux_ex_bind h
  refine ⟨r, h1, fun x y => ?_⟩
  simp only at h2
  split_ifs at h2
  · exact absurd h2 (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
  obtain ⟨u, h3, h4⟩ := aux_ex_bind h2
  obtain ⟨cs, h5, h6⟩ := aux_ex_bind h4
  cases h6
  have key := aux_casesOf_iff _ _ _ x y u [] cs h5
  rw [aux_conjuncts_iff _ r.2 u h3] at key
  refine key.trans ⟨fun H => H.resolve_left ?_, Or.inr⟩
  rintro ⟨_, hc, _⟩
  cases hc

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

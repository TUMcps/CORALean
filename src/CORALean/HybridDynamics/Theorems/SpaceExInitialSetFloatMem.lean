module

public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.ExprAffineFloatEval
public import CORALean.HybridDynamics.Theorems.SpaceExConditionFloatHolds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The initial states of a SpaceEx configuration

At `ℝ`, with exact elementary functions, the bounds that `SpaceEx.boundsFloat` collects are met by
a point exactly if it meets every condition on at most one variable (a strict one read as `≤`).
So every point that meets all conditions lies in the interval that `SpaceEx.initialSetFloat`
returns; conditions on several variables only make the set smaller, which the converter says in a
warning.

## Inputs
* `elem` – value of an elementary function
* `conds` – conditions
* `wanted` – variables of the interval
* `box` – bounds of the wanted variables
* `env` – value of every variable

## Hypotheses
* `helem` – the elementary functions are the real ones
* `hb` – the interval is built
* `h` – the point meets all conditions

## Conclusion
* the point lies in the interval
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
  change (decide (x ≤ y) && decide (y ≤ x)) = true ↔ x = y
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private lemma aux_not_le (x y : ℝ) : (!(FloatOps.le x y)) = true ↔ y < x := by
  change (!decide (x ≤ y)) = true ↔ y < x
  simp

/-- An upper bound tightened by `t`. -/
private lemma aux_upper (o : Option ℝ) (t x : ℝ) :
    (∀ u, some ((o.map fun u => minimum u t).getD t) = some u → x ≤ u) ↔
      (∀ u, o = some u → x ≤ u) ∧ x ≤ t := by
  have h : ∀ u : ℝ, minimum u t = min u t := fun _ => rfl
  cases o with
  | none => simp
  | some v => simp [h]

/-- A lower bound tightened by `t`. -/
private lemma aux_lower (o : Option ℝ) (t x : ℝ) :
    (∀ l, some ((o.map fun l => maximum l t).getD t) = some l → l ≤ x) ↔
      (∀ l, o = some l → l ≤ x) ∧ t ≤ x := by
  have h : ∀ l : ℝ, maximum l t = max l t := fun _ => rfl
  cases o with
  | none => simp
  | some v => simp [h]

/-- One condition adds its bounds. -/
private lemma aux_bound {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (bounds bounds' : SpaceEx.Bounds ℝ)
    (c : SpaceEx.Condition ℝ) (h : SpaceEx.boundFloat elem bounds c = .ok bounds')
    (env : ℕ → ℝ) : -- --- CONCL ---
    (∀ v, SpaceEx.IsInBounds (bounds' v) (env v)) ↔
      (∀ v, SpaceEx.IsInBounds (bounds v) (env v)) ∧
        (c.IsOnOneVariable elem → c.HoldsClosed env) := by -- --- PROOF ---
  -- by the number of variables of the condition
  simp only [SpaceEx.boundFloat, bind, Except.bind] at h
  split at h
  · cases h
  rename_i r hr
  split at h
  · -- no variable
    rename_i k
    have hv := ExprData.affineFloat_eval helem c.f hr env
    simp only [ExprData.Split.value, List.map_nil, List.sum_nil, add_zero] at hv
    rcases Bool.eq_false_or_eq_true
        (if c.equality then !SpaceEx.same k zero else !(le k zero)) with hf | hf
    · rw [if_pos hf] at h
      cases h
    rw [if_neg (by rw [hf]; decide)] at h
    obtain rfl := Except.ok.inj h
    have hc : c.HoldsClosed env := by
      unfold SpaceEx.Condition.HoldsClosed
      rw [hv]
      split_ifs at hf ⊢ with he
      · rw [Bool.not_eq_false'] at hf
        exact aux_same.1 hf
      · rw [← Bool.not_eq_true, aux_not_le] at hf
        exact not_lt.1 hf
    exact ⟨fun h => ⟨h, fun _ => hc⟩, fun h => h.1⟩
  · -- one variable
    rename_i v a k
    have hv := ExprData.affineFloat_eval helem c.f hr env
    simp only [ExprData.Split.value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hv
    -- the coefficient is not 0: such a variable is dropped from the split
    have ha : a ≠ 0 := by
      have h' := hr
      simp only [ExprData.affineFloat, bind, Except.bind] at h'
      split at h'
      · cases h'
      split at h'
      swap
      · cases h'
      have h2 := Option.some.inj (Except.ok.inj h')
      have hm : (v, a) ∈ [(v, a)] := List.mem_cons_self
      rw [← (Prod.mk.inj h2).1, List.mem_filter] at hm
      intro h0
      have hz : SpaceEx.same a (zero : ℝ) = true := aux_same.2 h0
      have := hm.2
      rw [show (le a (zero : ℝ) && le (zero : ℝ) a) = SpaceEx.same a zero from rfl, hz] at this
      cases this
    -- the bound of the variable
    have hone : c.IsOnOneVariable elem := ⟨[(v, a)], k, hr, le_rfl⟩
    set t : ℝ := if SpaceEx.same k zero then zero else divUp (FloatOps.neg k) a with ht
    have htv : t = -k / a := by
      rw [ht]
      split_ifs with h0
      · rw [aux_same.1 h0, show (zero : ℝ) = 0 from rfl, neg_zero, zero_div]
      · rfl
    -- the condition is `a * (x - t) ≤ 0` or `= 0`
    have hc : c.HoldsClosed env ↔
        (((c.equality || !(le a (zero : ℝ))) = true → env v ≤ t) ∧
          ((c.equality || !(le (zero : ℝ) a)) = true → t ≤ env v)) := by
      have h0 : (zero : ℝ) = 0 := rfl
      have hf : c.f.eval env = a * (env v - t) := by
        rw [hv, htv]
        field_simp
        ring
      unfold SpaceEx.Condition.HoldsClosed
      rw [hf, Bool.or_eq_true, Bool.or_eq_true, aux_not_le, aux_not_le, h0]
      -- an inequality bounds one side by the sign of `a`, an equality both
      cases c.equality
      · simp only [Bool.false_eq_true, false_or, if_false]
        rcases lt_or_gt_of_ne ha with h | h
        · constructor
          · intro h1
            refine ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun _ => ?_⟩
            by_contra hc
            exact absurd h1 (not_le.2 (mul_pos_of_neg_of_neg h (by linarith)))
          · intro h1
            exact mul_nonpos_of_nonpos_of_nonneg h.le (by linarith [h1.2 h])
        · constructor
          · intro h1
            refine ⟨fun _ => ?_, fun h2 => absurd h2 (not_lt.2 h.le)⟩
            by_contra hc
            exact absurd h1 (not_le.2 (mul_pos h (by linarith)))
          · intro h1
            exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith [h1.1 h])
      · simp only [true_or, if_true, forall_const, mul_eq_zero, ha, false_or, sub_eq_zero]
        exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    -- the tightened bounds of the variable say the old ones and the condition
    have hnew : SpaceEx.IsInBounds
        (if (c.equality || !(le zero a)) = true then
            some (((bounds v).1.map fun l => maximum l t).getD t) else (bounds v).1,
          if (c.equality || !(le a zero)) = true then
            some (((bounds v).2.map fun u => minimum u t).getD t) else (bounds v).2) (env v) ↔
        SpaceEx.IsInBounds (bounds v) (env v) ∧ c.HoldsClosed env := by
      rw [hc]
      unfold SpaceEx.IsInBounds
      dsimp only
      split_ifs with h1 h2 h2 <;> simp only [aux_upper, aux_lower, h1, h2,
        Bool.false_eq_true, false_implies, forall_const, and_true, true_and] <;> tauto
    cases h
    -- only the bounds of that variable change
    rw [show (c.IsOnOneVariable elem → c.HoldsClosed env) = c.HoldsClosed env from
      propext ⟨fun h => h hone, fun h _ => h⟩]
    constructor
    · intro h
      have h' := hnew.1 (by simpa only [Function.update_self] using h v)
      refine ⟨fun w => ?_, h'.2⟩
      by_cases hw : w = v
      · rw [hw]
        exact h'.1
      · simpa only [Function.update_of_ne hw] using h w
    · intro h w
      by_cases hw : w = v
      · rw [hw]
        simpa only [Function.update_self] using hnew.2 ⟨h.1 v, h.2⟩
      · simpa only [Function.update_of_ne hw] using h.1 w
  · -- not affine, or several variables
    rename_i h1 h2
    cases h
    have hno : ¬ c.IsOnOneVariable elem := by
      rintro ⟨a, k, he, hl⟩
      rw [hr] at he
      have he' := Except.ok.inj he
      rcases a with _ | ⟨⟨v, a⟩, rest⟩
      · exact h1 k he'
      · rcases rest with _ | ⟨x, rest⟩
        · exact h2 v a k he'
        · simp at hl
    exact ⟨fun h => ⟨h, fun h' => absurd h' hno⟩, fun h => h.1⟩


private lemma aux_boundsFloat_mem {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (conds : List (SpaceEx.Condition ℝ))
    {bounds : SpaceEx.Bounds ℝ} (h : SpaceEx.boundsFloat elem conds = .ok bounds)
    (env : ℕ → ℝ) : -- --- CONCL ---
    (∀ v, SpaceEx.IsInBounds (bounds v) (env v)) ↔
      ∀ c ∈ conds, c.IsOnOneVariable elem → c.HoldsClosed env := by -- --- PROOF ---
  -- one condition after the other
  have main : ∀ (conds : List (SpaceEx.Condition ℝ)) (b0 : SpaceEx.Bounds ℝ),
      conds.foldlM (SpaceEx.boundFloat elem) b0 = .ok bounds →
        ((∀ v, SpaceEx.IsInBounds (bounds v) (env v)) ↔
          (∀ v, SpaceEx.IsInBounds (b0 v) (env v)) ∧
            ∀ c ∈ conds, c.IsOnOneVariable elem → c.HoldsClosed env) := by
    intro conds
    induction conds with
    | nil =>
      intro b0 h
      cases h
      simp
    -- one condition and then the rest
    | cons c rest ih =>
      intro b0 h
      simp only [List.foldlM_cons, bind, Except.bind] at h
      split at h
      · cases h
      rename_i b1 h1
      rw [ih b1 h, aux_bound helem b0 b1 c h1 env, List.forall_mem_cons, and_assoc]
  rw [main conds _ h]
  refine and_iff_right fun v => ?_
  unfold SpaceEx.IsInBounds
  simp


-- =======================================  MAIN THEOREM  ======================================= --

/-- Every point that meets all conditions lies in the interval of the initial states. -/
theorem SpaceEx.initialSetFloat_mem {elem : ExprFn → ℝ → Except String ℝ}
    (helem : ∀ f a b, elem f a = .ok b → b = f.eval a) (conds : List (SpaceEx.Condition ℝ))
    (wanted : List ℕ) {box : List (Option ℝ × Option ℝ)}
    (hb : SpaceEx.initialSetFloat elem conds wanted = .ok box) (env : ℕ → ℝ)
    (h : ∀ c ∈ conds, c.HoldsClosed env) : -- --- CONCL ---
    List.Forall₂ (fun v b => SpaceEx.IsInBounds b (env v)) wanted box := by -- --- PROOF ---
  simp only [SpaceEx.initialSetFloat, bind, Except.bind] at hb
  split at hb
  · cases hb
  rename_i bounds hbounds
  have hin : ∀ v, SpaceEx.IsInBounds (bounds v) (env v) :=
    (aux_boundsFloat_mem helem conds hbounds env).2 fun c hc _ => h c hc
  clear hbounds h
  -- variable by variable
  induction wanted generalizing box with
  | nil =>
    cases hb
    exact List.Forall₂.nil
  | cons v rest ih =>
    simp only [List.mapM_cons, bind, Except.bind] at hb
    split at hb
    · cases hb
    rename_i b hbv
    split at hb
    · cases hb
    rename_i bs hbs
    cases hb
    refine List.Forall₂.cons ?_ (ih hbs)
    -- its bounds are the collected ones
    have : b = bounds v := by
      split at hbv
      · cases hbv
      · rename_i l u hlu
        split at hbv
        · cases hbv
        · cases hbv
          exact hlu.symm
      · cases hbv
        rfl
    exact this ▸ hin v

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

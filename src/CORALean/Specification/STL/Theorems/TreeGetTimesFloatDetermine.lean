module

public import CORALean.Specification.STL.Definitions.Basic
public import CORALean.Specification.STL.Definitions.TreeHasExactShifts
public import CORALean.Specification.STL.Operations.TreeGetTimesFloat
public import CORALean.Specification.STL.Operations.TreeToReal
public import CORALean.Specification.STL.Definitions.TreeHasAllTimes
public import CORALean.Specification.STL.Theorems.ShiftShift
public import CORALean.Specification.STL.Theorems.ShiftZero
public import CORALean.Specification.STLInterval.Theorems.SetStlInterval
public import CORALean.Specification.STLInterval.Theorems.SetPlusOuter
public import CORALean.Specification.STLInterval.Theorems.SetPlusNumOuter

@[expose] public section

/-!
# The parts at the times of `getTimesFloat` decide the formula

Two traces on which every listed part holds at the same ones of its listed times satisfy the
formula at time `0` alike. The windows are rounded outward. A `next` outside every window moves a
point, which has to be exact there (`HasExactShifts`).

## Inputs
* `φ` – formula
* `ξ` – trace
* `ζ` – trace

## Hypotheses
* `hφ` – every time bound denotes a nonnegative real
* `hx` – the moved points are exact

## Conclusion
* for the list `l` of `getTimesFloat` from the point `0`: if the traces agree on every part of `l`
  at its times, then `ξ` satisfies the formula if and only if `ζ` does
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic
open scoped NNReal Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ExactLe 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The traces agree on the formula at the times `T`. -/
private def aux_Agree (ξ ζ : ℝ≥0 → Fin n → ℝ) (φ : STL.Tree 𝕋 𝕋 n) (T : Set ℝ) : Prop :=
  ∀ s : ℝ≥0, (s : ℝ) ∈ T →
    (φ.toReal.Satisfies (Time.shift ξ s) ↔ φ.toReal.Satisfies (Time.shift ζ s))

/-- An operator with the window `[a, b]` looks at its operand at the listed times. -/
private theorem aux_under {a b : 𝕋} (ha : 0 ≤ toReal a) {T U : STL.TimeAt 𝕋}
    (h : STL.Tree.step_under a b T = some U) {s r : ℝ} (hs : s ∈ T.set)
    (hr : toReal a ≤ r ∧ r ≤ toReal b) : -- --- CONCL ---
    r + s ∈ U.set := by -- --- PROOF ---
  have hw : r ∈ (STLInterval.stlIntervalBounds a (some b) true true).set := by
    rw [STLInterval.stlIntervalBounds, dif_pos (by rwa [toReal_zero_eq]),
      STLInterval.set_stlInterval]
    refine ⟨?_, ?_⟩
    · rcases lt_or_eq_of_le hr.1 with h1 | h1
      · exact Or.inl (EReal.coe_lt_coe_iff.mpr h1)
      · exact Or.inr ⟨rfl, by rw [h1]⟩
    · rcases lt_or_eq_of_le hr.2 with h2 | h2
      · exact Or.inl (EReal.coe_lt_coe_iff.mpr h2)
      · exact Or.inr ⟨rfl, by rw [h2]; rfl⟩
  -- the point is shifted into a window, the window is added to the window
  cases T with
  | point t =>
    simp only [STL.Tree.step_under, Option.map_eq_some_iff] at h
    obtain ⟨I, hI, rfl⟩ := h
    unfold STL.Tree.step_shiftWindow at hI
    split_ifs at hI
    cases hI
    rw [Set.mem_singleton_iff.mp hs]
    exact STLInterval.set_plusNum_outer _ _ _ ⟨r, hw, rfl⟩
  | window I =>
    cases h
    exact STLInterval.set_plus_outer _ _ (Set.add_mem_add hw hs)

/-- An until witness reads its operands at the times up to the bound and inside the window. -/
private theorem aux_witness {P Q P' Q' : (ℝ≥0 → Fin n → ℝ) → Prop} {a b : ℝ≥0}
    {ξ ζ : ℝ≥0 → Fin n → ℝ} {s : ℝ≥0}
    (hP : ∀ t ≤ b, (P (Time.shift ξ (t + s)) ↔ P' (Time.shift ζ (t + s))))
    (hQ : ∀ t, a ≤ t → t ≤ b → (Q (Time.shift ξ (t + s))
      ↔ Q' (Time.shift ζ (t + s)))) : -- --- CONCL ---
    STL.Tree.HasUntilWitness a b P Q (Time.shift ξ s)
      ↔ STL.Tree.HasUntilWitness a b P' Q' (Time.shift ζ s) := by -- --- PROOF ---
  unfold STL.Tree.HasUntilWitness
  simp only [Time.shift_shift]
  refine exists_congr fun t => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  exact and_congr (hQ t h1 h2) (forall₂_congr fun t' ht' => hP t' (ht'.le.trans h2))

/-- The times of an operand of an operator with a window decide it at all shifts in the window. -/
private theorem aux_window {φ : STL.Tree 𝕋 𝕋 n} {a b : 𝕋} (ha : 0 ≤ toReal a)
    (hb : 0 ≤ toReal b) {T U : STL.TimeAt 𝕋} (h : STL.Tree.step_under a b T = some U)
    {ξ ζ : ℝ≥0 → Fin n → ℝ} (hA : aux_Agree ξ ζ φ U.set) {s : ℝ≥0} (hs : (s : ℝ) ∈ T.set)
    (t : ℝ≥0) (h1 : (toReal a).toNNReal ≤ t) (h2 : t ≤ (toReal b).toNNReal) : -- --- CONCL ---
    φ.toReal.Satisfies (Time.shift ξ (t + s))
      ↔ φ.toReal.Satisfies (Time.shift ζ (t + s)) := by -- --- PROOF ---
  refine hA (t + s) ?_
  rw [NNReal.coe_add]
  refine aux_under ha h hs ⟨?_, ?_⟩
  · have := NNReal.coe_le_coe.mpr h1
    rwa [Real.coe_toNNReal _ ha] at this
  · have := NNReal.coe_le_coe.mpr h2
    rwa [Real.coe_toNNReal _ hb] at this

/-- The time under an operator is a window. -/
private theorem aux_not_point {a b : 𝕋} {T U : STL.TimeAt 𝕋}
    (h : STL.Tree.step_under a b T = some U) (t : 𝕋) : -- --- CONCL ---
    U ≠ .point t := by -- --- PROOF ---
  cases T with
  | point _ =>
    simp only [STL.Tree.step_under, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    simp
  | window _ =>
    cases h
    simp

omit [ExactLe 𝕋] in
/-- A part that is listed with the time of the formula decides it. -/
private theorem aux_leaf {ξ ζ : ℝ≥0 → Fin n → ℝ} {χ : STL.Tree 𝕋 𝕋 n} {T : STL.TimeAt 𝕋}
    {l : List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋)} (e : some [(χ, T)] = some l)
    (h : ∀ p ∈ l, aux_Agree ξ ζ p.1 p.2.set) : aux_Agree ξ ζ χ T.set := by
  cases e
  exact h (χ, T) (List.mem_singleton_self _)

omit [ExactLe 𝕋] in
/-- The lists of two operands. -/
private theorem aux_both {x y : Option (List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋))}
    {l : List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋)}
    (e : (do pure ((← x) ++ (← y))) = some l) {P : STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋 → Prop}
    (h : ∀ p ∈ l, P p) : -- --- CONCL ---
    ∃ l₁ l₂, x = some l₁ ∧ y = some l₂ ∧ (∀ p ∈ l₁, P p) ∧ (∀ p ∈ l₂, P p) := by -- --- PROOF ---
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at e
  obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := e
  exact ⟨l₁, l₂, h₁, h₂, fun p hp => h p (List.mem_append_left _ hp),
    fun p hp => h p (List.mem_append_right _ hp)⟩

/-- The two windows of `until` and `release`, the left one from `0`. -/
private theorem aux_binary {a b : 𝕋} {φ ψ : STL.Tree 𝕋 𝕋 n} {T : STL.TimeAt 𝕋}
    {l : List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋)}
    (e : (do
      let l ← φ.getTimesFloat (← STL.Tree.step_under zero b T)
      let r ← ψ.getTimesFloat (← STL.Tree.step_under a b T)
      pure (l ++ r)) = some l) {P : STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋 → Prop}
    (h : ∀ p ∈ l, P p) : -- --- CONCL ---
    ∃ U V l₁ l₂, STL.Tree.step_under zero b T = some U ∧ STL.Tree.step_under a b T = some V ∧
      φ.getTimesFloat U = some l₁ ∧ ψ.getTimesFloat V = some l₂ ∧
      (∀ p ∈ l₁, P p) ∧ (∀ p ∈ l₂, P p) := by -- --- PROOF ---
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at e
  obtain ⟨U, hU, l₁, h₁, V, hV, l₂, h₂, rfl⟩ := e
  exact ⟨U, V, l₁, l₂, hU, hV, h₁, h₂, fun p hp => h p (List.mem_append_left _ hp),
    fun p hp => h p (List.mem_append_right _ hp)⟩

/-- The induction: agreement at the listed times gives agreement of the formula at its time. -/
private theorem aux_determine {ξ ζ : ℝ≥0 → Fin n → ℝ} (φ : STL.Tree 𝕋 𝕋 n)
    (hφ : φ.HasAllTimes (fun a => 0 ≤ toReal a)) (T : STL.TimeAt 𝕋)
    (hx : ∀ t, T = .point t → φ.HasExactShifts t) (l : List (STL.Tree 𝕋 𝕋 n × STL.TimeAt 𝕋))
    (hl : φ.getTimesFloat T = some l) (h : ∀ p ∈ l, aux_Agree ξ ζ p.1 p.2.set) : -- --- CONCL ---
    aux_Agree ξ ζ φ T.set := by -- --- PROOF ---
  have h0 : 0 ≤ toReal (zero : 𝕋) := by rw [toReal_zero]
  induction φ generalizing T l with
  -- the leaves are listed as they are
  | tt => exact aux_leaf (by rwa [STL.Tree.getTimesFloat] at hl <;> simp) h
  | ff => exact aux_leaf (by rwa [STL.Tree.getTimesFloat] at hl <;> simp) h
  | cmp op e₁ e₂ => exact aux_leaf (by rwa [STL.Tree.getTimesFloat] at hl <;> simp) h
  -- the connectives pass the time of the formula on
  | not φ ih =>
    rw [STL.Tree.getTimesFloat] at hl
    split_ifs at hl
    · exact fun s hs => not_congr (ih hφ T hx l hl h s hs)
    · exact aux_leaf hl h
  | and φ ψ ih₁ ih₂ =>
    rw [STL.Tree.getTimesFloat] at hl
    split_ifs at hl
    · obtain ⟨l₁, l₂, e₁, e₂, a₁, a₂⟩ := aux_both hl h
      exact fun s hs => and_congr (ih₁ hφ.1 T (fun t e => (hx t e).1) l₁ e₁ a₁ s hs)
        (ih₂ hφ.2 T (fun t e => (hx t e).2) l₂ e₂ a₂ s hs)
    · exact aux_leaf hl h
  | or φ ψ ih₁ ih₂ =>
    rw [STL.Tree.getTimesFloat] at hl
    split_ifs at hl
    · obtain ⟨l₁, l₂, e₁, e₂, a₁, a₂⟩ := aux_both hl h
      exact fun s hs => or_congr (ih₁ hφ.1 T (fun t e => (hx t e).1) l₁ e₁ a₁ s hs)
        (ih₂ hφ.2 T (fun t e => (hx t e).2) l₂ e₂ a₂ s hs)
    · exact aux_leaf hl h
  -- `next` reads its operand `a` later: the moved point, or the shifted window
  | next a φ ih =>
    intro s hs
    show φ.toReal.Satisfies (Time.shift (Time.shift ξ s) (toReal a).toNNReal)
      ↔ φ.toReal.Satisfies (Time.shift (Time.shift ζ s) (toReal a).toNNReal)
    simp only [Time.shift_shift]
    have ha : ((toReal a).toNNReal : ℝ) = toReal a := Real.coe_toNNReal _ hφ.1
    -- the time of the formula: a point or a window
    cases T with
    | point t =>
      rw [STL.Tree.getTimesFloat] at hl
      have hex := hx t rfl
      refine ih hφ.2 (.point (addUp a t)) (fun u e => by cases e; exact hex.2) l hl h _ ?_
      show (((toReal a).toNNReal + s : ℝ≥0) : ℝ) = toReal (addUp a t)
      rw [NNReal.coe_add, ha, hex.1, Set.mem_singleton_iff.mp hs]
    | window I =>
      rw [STL.Tree.getTimesFloat] at hl
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
      obtain ⟨J, hJ, hl⟩ := hl
      refine ih hφ.2 (.window J) (fun u e => by cases e) l hl h _ ?_
      unfold STL.Tree.step_shiftWindow at hJ
      split_ifs at hJ
      cases hJ
      refine STLInterval.set_plusNum_outer _ _ _ ⟨s, hs, ?_⟩
      rw [NNReal.coe_add, ha, add_comm]
  -- the operators with a window: the witness reads its operands at listed times
  | «until» a b φ ψ ih₁ ih₂ =>
    rw [STL.Tree.getTimesFloat] at hl
    obtain ⟨U, V, l₁, l₂, hU, hV, e₁, e₂, a₁, a₂⟩ := aux_binary hl h
    have A := ih₁ hφ.2.2.1 U (fun t e => absurd e (aux_not_point hU t)) l₁ e₁ a₁
    have B := ih₂ hφ.2.2.2 V (fun t e => absurd e (aux_not_point hV t)) l₂ e₂ a₂
    intro s hs
    exact aux_witness
      (fun t ht => aux_window h0 hφ.2.1 hU A hs t (by simp [toReal_zero]) ht)
      (fun t h1 h2 => aux_window hφ.1 hφ.2.1 hV B hs t h1 h2)
  | release a b φ ψ ih₁ ih₂ =>
    rw [STL.Tree.getTimesFloat] at hl
    obtain ⟨U, V, l₁, l₂, hU, hV, e₁, e₂, a₁, a₂⟩ := aux_binary hl h
    have A := ih₁ hφ.2.2.1 U (fun t e => absurd e (aux_not_point hU t)) l₁ e₁ a₁
    have B := ih₂ hφ.2.2.2 V (fun t e => absurd e (aux_not_point hV t)) l₂ e₂ a₂
    intro s hs
    exact not_congr (aux_witness
      (fun t ht => not_congr (aux_window h0 hφ.2.1 hU A hs t (by simp [toReal_zero]) ht))
      (fun t h1 h2 => not_congr (aux_window hφ.1 hφ.2.1 hV B hs t h1 h2)))
  -- `finally` and `globally` are untils with `true` on the left
  | «finally» a b φ ih =>
    rw [STL.Tree.getTimesFloat] at hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨V, hV, hl⟩ := hl
    have B := ih hφ.2.2 V (fun t e => absurd e (aux_not_point hV t)) l hl h
    intro s hs
    exact aux_witness (P := fun _ => True) (P' := fun _ => True) (fun _ _ => Iff.rfl)
      (fun t h1 h2 => aux_window hφ.1 hφ.2.1 hV B hs t h1 h2)
  | globally a b φ ih =>
    rw [STL.Tree.getTimesFloat] at hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨V, hV, hl⟩ := hl
    have B := ih hφ.2.2 V (fun t e => absurd e (aux_not_point hV t)) l hl h
    intro s hs
    exact not_congr (aux_witness (P := fun _ => True) (P' := fun _ => True) (fun _ _ => Iff.rfl)
      (fun t h1 h2 => not_congr (aux_window hφ.1 hφ.2.1 hV B hs t h1 h2)))


-- =======================================  MAIN THEOREM  ======================================= --

theorem STL.Tree.satisfies_iff_of_getTimesFloat (φ : STL.Tree 𝕋 𝕋 n)
    (hφ : φ.HasAllTimes (fun a => 0 ≤ SoundFloatArithmetic.toReal a))
    (hx : φ.HasExactShifts zero) (ξ ζ : ℝ≥0 → Fin n → ℝ) : -- --- CONCL ---
    ∀ l ∈ φ.getTimesFloat (.point zero),
      (∀ p ∈ l, ∀ s : ℝ≥0, (s : ℝ) ∈ p.2.set →
        (p.1.toReal.Satisfies (Time.shift ξ s) ↔ p.1.toReal.Satisfies (Time.shift ζ s))) →
      (φ.toReal.Satisfies ξ ↔ φ.toReal.Satisfies ζ) := by -- --- PROOF ---
  intro l hl h
  have := aux_determine (ξ := ξ) (ζ := ζ) φ hφ (.point zero)
    (fun t e => by cases e; exact hx) l hl h 0 (by simp [STL.TimeAt.set, toReal_zero])
  simpa only [Time.shift_zero] using this

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

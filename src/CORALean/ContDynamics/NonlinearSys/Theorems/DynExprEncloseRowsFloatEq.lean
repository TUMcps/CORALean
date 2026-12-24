module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseRowsFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic

@[expose] public section

/-!
# The cached evaluation of tables of trees is `encloseFloat` of every tree

The bits are the same, so whatever holds of `encloseFloat` holds of `encloseRowsFloat`.

## Inputs
* `p` – depth of the elementary functions
* `X` – state box
* `U` – input box
* `T` – rows of trees

## Hypotheses
* none

## Conclusion
* every entry is the box `encloseFloat` gives
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- Trees taken for the same are equal. -/
private theorem aux_identical_eq {a b : DynExpr 𝕋}
    (h : DynExpr.step_identical a b = true) : -- --- CONCL ---
    a = b := by -- --- PROOF ---
  -- node by node: two different nodes are never taken for the same
  induction a generalizing b with
  | zero | one | x | u | const =>
    cases b <;> simp only [DynExpr.step_identical, beq_iff_eq, Bool.false_eq_true] at h <;>
      first
      | rfl
      | rw [h]
  | add a a' ih ih' | sub a a' ih ih' | mul a a' ih ih' | div a a' ih ih' =>
    cases b <;> simp only [DynExpr.step_identical, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [ih h.1, ih' h.2]
  | neg a ih | sin a ih | cos a ih | exp a ih | sqrt a ih | log a ih | tan a ih | atan a ih =>
    cases b <;> simp only [DynExpr.step_identical, Bool.false_eq_true] at h
    rw [ih h]
  | pow a k ih =>
    cases b <;> simp only [DynExpr.step_identical, Bool.and_eq_true, beq_iff_eq,
      Bool.false_eq_true] at h
    rw [ih h.1, h.2]

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
/-- With a table of true entries the cached evaluation is `encloseFloat`. -/
private theorem aux_cached_eq {p : ℕ} {X : Interval (Vec 𝕋 n)} {U : Interval (Vec 𝕋 m)}
    {table : List (DynExpr 𝕋 × Interval (Vec 𝕋 1) × Interval (Vec 𝕋 1))}
    (htable : ∀ t ∈ table, t.2.1 = Interval.sin p (t.1.encloseFloat p X U) ∧
      t.2.2 = Interval.cos p (t.1.encloseFloat p X U)) (e : DynExpr 𝕋) : -- --- CONCL ---
    DynExpr.step_encloseCached p X U table e = e.encloseFloat p X U := by -- --- PROOF ---
  -- a hit is the box of the very argument
  have hhit : ∀ (a : DynExpr 𝕋) (t), table.find? (fun t => DynExpr.step_identical t.1 a) = some t →
      t.2.1 = Interval.sin p (a.encloseFloat p X U) ∧
        t.2.2 = Interval.cos p (a.encloseFloat p X U) := fun a t ht => by
    have h := List.find?_some ht
    rw [← aux_identical_eq h]
    exact htable t (List.mem_of_find?_eq_some ht)
  induction e with
  | sin a ih =>
    simp only [DynExpr.step_encloseCached, DynExpr.encloseFloat, ih, Interval.materialise_eq]
    split
    · exact (hhit a _ ‹_›).1
    · rfl
  | cos a ih =>
    simp only [DynExpr.step_encloseCached, DynExpr.encloseFloat, ih, Interval.materialise_eq]
    split
    · exact (hhit a _ ‹_›).2
    · rfl
  | _ => simp only [DynExpr.step_encloseCached, DynExpr.encloseFloat, Interval.materialise_eq, *]


-- =======================================  MAIN THEOREM  ======================================= --

omit [SoundFloatArithmetic 𝕋] [ToRat 𝕋] in
theorem DynExpr.encloseRowsFloat_eq (p : ℕ) (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m))
    (T : Array (Array (DynExpr 𝕋))) : -- --- CONCL ---
    DynExpr.encloseRowsFloat p X U T
      = T.map (·.map (DynExpr.encloseFloat p X U)) := by -- --- PROOF ---
  unfold DynExpr.encloseRowsFloat
  dsimp only
  -- the table is built without one, so its entries are true, and then every tree's box is
  congr 1
  funext row
  congr 1
  funext e
  refine aux_cached_eq (fun t ht => ?_) e
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
  have h := aux_cached_eq (p := p) (X := X) (U := U) (table := []) (by simp) a
  dsimp only
  rw [h, Interval.materialise_eq, Interval.materialise_eq]
  exact ⟨rfl, rfl⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.SpaceExSemantics
public import CORALean.Global.ExprSameEval
public import CORALean.Global.ExprSubstituteFloatEval
public import CORALean.HybridDynamics.Theorems.SpaceExConditionFloatHolds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The level set of a conjunction of conditions

The functions that `SpaceEx.levelSetFloat` returns hold at a point exactly if the conditions hold
(a strict one read as `≤`) where every variable has the value of the expression that replaces it.
Merging the two conditions `a - b ≤ 0` and `b - a ≤ 0` into an equality and dropping a repeated
condition changes nothing.

## Inputs
* `values` – expression of every variable in the states
* `conds` – conditions
* `out` – functions of the level set, with `true` for an equality
* `env` – value of every state

## Hypotheses
* `h` – the level set is built

## Conclusion
* the point meets the conditions iff it lies in the level set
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

/-- Marking a function that `p` picks adds nothing if each function that `p` picks is known to be
`0` where it holds together with the rest. -/
private lemma aux_mark (env : ℕ → ℝ) (p : ExprData 𝕋 → Bool) (eq : Bool) (Q : Prop)
    (l : List (ExprData 𝕋 × Bool)) (hex : (l.any fun e => p e.1) = true)
    (hq : ∀ g b, p g = true → (SpaceEx.IsInLevel env (g, b || eq) ↔
      SpaceEx.IsInLevel env (g, b) ∧ Q)) : -- --- CONCL ---
    (∀ e ∈ SpaceEx.mark p eq l, SpaceEx.IsInLevel env e) ↔
      (∀ e ∈ l, SpaceEx.IsInLevel env e) ∧ Q := by -- --- PROOF ---
  induction l with
  | nil => simp at hex
  | cons x rest ih =>
    obtain ⟨g, b⟩ := x
    simp only [SpaceEx.mark]
    split_ifs with h
    · simp only [List.forall_mem_cons, hq g b h]
      tauto
    · simp only [List.any_cons, h, Bool.false_or] at hex
      simp only [List.forall_mem_cons, ih hex]
      tauto

/-- Two functions written the same hold alike. -/
private lemma aux_same (env : ℕ → ℝ) (g f : ExprData 𝕋) (h : g.sameText f = true) :
    g.eval env = f.eval env := ExprData.eval_of_sameText h env

/-- Two functions written `a - b` and `b - a` have opposite values. -/
private lemma aux_opposite (env : ℕ → ℝ) (g f : ExprData 𝕋)
    (h : SpaceEx.oppositeExpr g f = true) : -- --- CONCL ---
    f.eval env = -g.eval env := by -- --- PROOF ---
  unfold SpaceEx.oppositeExpr at h
  split at h
  · rw [Bool.and_eq_true] at h
    simp only [ExprData.eval]
    rw [ExprData.eval_of_sameText h.1, ExprData.eval_of_sameText h.2]
    ring
  · cases h


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpaceEx.levelSetFloat_mem [ToRat 𝕋] (values : List (ExprData 𝕋))
    (conds : List (SpaceEx.Condition 𝕋)) {out : List (ExprData 𝕋 × Bool)}
    (h : SpaceEx.levelSetFloat values conds [] = .ok out) (env : ℕ → ℝ) : -- --- CONCL ---
    (∀ c ∈ conds, c.HoldsClosed fun i => (values[i]?).elim 0 (ExprData.eval env)) ↔
      ∀ e ∈ out, SpaceEx.IsInLevel env e := by -- --- PROOF ---
  set L : ℕ → ℝ := fun i => (values[i]?).elim 0 (ExprData.eval env) with hL
  have main : ∀ (conds : List (SpaceEx.Condition 𝕋)) (out0 : List (ExprData 𝕋 × Bool)),
      SpaceEx.levelSetFloat values conds out0 = .ok out →
        (((∀ c ∈ conds, c.HoldsClosed L) ∧ ∀ e ∈ out0, SpaceEx.IsInLevel env e) ↔
          ∀ e ∈ out, SpaceEx.IsInLevel env e) := by
    intro conds
    induction conds with
    | nil =>
      intro out0 h
      cases h
      simp
    -- one condition and then the rest
    | cons c rest ih =>
      intro out0 h
      simp only [SpaceEx.levelSetFloat, bind, Except.bind] at h
      split at h
      · cases h
      rename_i g hg
      have hc : c.HoldsClosed L ↔ SpaceEx.IsInLevel env (g, c.equality) := by
        unfold SpaceEx.Condition.HoldsClosed SpaceEx.IsInLevel
        rw [ExprData.eval_substituteFloat values c.f hg env]
      rw [List.forall_mem_cons, hc]
      -- the three ways the function joins the list
      split_ifs at h with h1 h2
      · -- the opposite condition is there
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
        have hm := aux_mark env (SpaceEx.oppositeExpr · g) true
          (SpaceEx.IsInLevel env (g, c.equality)) out0 h1.2 (fun f b hf => by
            have hv := aux_opposite env f g hf
            simp only [SpaceEx.IsInLevel, Bool.or_true, if_true, h1.1, Bool.false_eq_true,
              if_false, hv]
            split_ifs
            · exact ⟨fun h => ⟨h, by rw [h, neg_zero]⟩, fun h => h.1⟩
            · exact ⟨fun h => ⟨h.le, by rw [h, neg_zero]⟩,
                fun h => le_antisymm h.1 (by linarith [h.2])⟩)
        rw [← ih _ h, hm]
        tauto
      · -- the same function is there
        have hm := aux_mark env (·.sameText g) c.equality
          (SpaceEx.IsInLevel env (g, c.equality)) out0 h2 (fun f b hf => by
            have hv := aux_same env f g hf
            simp only [SpaceEx.IsInLevel, ← hv]
            cases b <;> cases c.equality <;>
              simp only [Bool.or_true, Bool.or_false, Bool.or_self, if_true, Bool.false_eq_true,
                if_false] <;>
              exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1, h.2]⟩)
        rw [← ih _ h, hm]
        tauto
      · rw [← ih _ h]
        simp only [List.forall_mem_append, List.forall_mem_singleton]
        tauto
  rw [← main conds [] h]
  simp

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

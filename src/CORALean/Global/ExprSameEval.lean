module

public import CORALean.Global.ExprEval
public import CORALean.Global.ExprSame
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two expressions that are written the same have the same value

At every point two expressions that `ExprData.sameText` identifies have the same value: how a
chain of sums or products is bracketed does not change a real value.

## Inputs
* `a` – first expression
* `b` – second expression
* `env` – value of every variable

## Hypotheses
* `h` – the two are written the same

## Conclusion
* the two values are equal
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

omit [SoundFloatArithmetic 𝕋] in
/-- Two comparisons both ways give equal values. -/
private lemma aux_toReal [SoundFloatArithmetic 𝕋] {v w : 𝕋} (h : (le v w && le w v) = true) :
    toReal v = toReal w := by
  rw [Bool.and_eq_true] at h
  exact le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)

/-- A sum bracketed from the left keeps its value. -/
private lemma aux_addLeft (env : ℕ → ℝ) (a b : ExprData 𝕋) :
    (ExprData.addLeft a b).eval env = a.eval env + b.eval env := by
  induction b with
  | add b c ih _ => simp only [ExprData.addLeft, ExprData.eval, ih]; ring
  | sub b c ih _ => simp only [ExprData.addLeft, ExprData.eval, ih]; ring
  | _ => rfl

/-- A product bracketed from the left keeps its value. -/
private lemma aux_mulLeft (env : ℕ → ℝ) (a b : ExprData 𝕋) :
    (ExprData.mulLeft a b).eval env = a.eval env * b.eval env := by
  induction b with
  | mul b c ih _ => simp only [ExprData.mulLeft, ExprData.eval, ih]; ring
  | div b c ih _ => simp only [ExprData.mulLeft, ExprData.eval, ih]; ring
  | _ => rfl

/-- The tree of the text keeps the value. -/
private lemma aux_reassoc (env : ℕ → ℝ) (e : ExprData 𝕋) :
    e.reassoc.eval env = e.eval env := by
  induction e with
  | const v | var i => rfl
  | _ => simp only [ExprData.reassoc, ExprData.eval, aux_addLeft, aux_mulLeft, *]

/-- Equal trees have equal values. -/
private lemma aux_equal (env : ℕ → ℝ) (x y : ExprData 𝕋) (h : x.equalFloat y = true)
    : -- --- CONCL ---
    x.eval env = y.eval env := by -- --- PROOF ---
  induction x generalizing y with
  | const v =>
    cases y with
    | const w => exact aux_toReal h
    | _ => cases h
  | var i =>
    cases y with
    | var j => simp only [ExprData.eval, beq_iff_eq.1 h]
    | _ => cases h
  -- the operations of two operands, operand by operand
  | add a b iha ihb =>
    cases y with
    | add c d =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, ihb _ h'.2]
    | _ => cases h
  | sub a b iha ihb =>
    cases y with
    | sub c d =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, ihb _ h'.2]
    | _ => cases h
  -- products and quotients alike
  | mul a b iha ihb =>
    cases y with
    | mul c d =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, ihb _ h'.2]
    | _ => cases h
  | div a b iha ihb =>
    cases y with
    | div c d =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, ihb _ h'.2]
    | _ => cases h
  -- the operations of one operand, with their exponent or function
  | neg a iha =>
    cases y with
    | neg c => simp only [ExprData.eval, iha _ h]
    | _ => cases h
  | pow a n iha =>
    cases y with
    | pow c m =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, beq_iff_eq.1 h'.2]
    | _ => cases h
  | rpow a p iha =>
    cases y with
    | rpow c q =>
      have h' := Bool.and_eq_true_iff.1 h
      simp only [ExprData.eval, iha _ h'.1, aux_toReal h'.2]
    | _ => cases h
  -- the same function
  | fn f a iha =>
    cases y with
    | fn g c =>
      have h' := Bool.and_eq_true_iff.1 h
      have hfg : f = g := by
        have := h'.1
        cases f <;> cases g <;> first | rfl | cases this
      simp only [ExprData.eval, hfg, iha _ h'.2]
    | _ => cases h


-- =======================================  MAIN THEOREM  ======================================= --

theorem ExprData.eval_of_sameText {a b : ExprData 𝕋} (h : a.sameText b = true)
    (env : ℕ → ℝ) :
    a.eval env = b.eval env := by
  rw [← aux_reassoc env a, ← aux_reassoc env b]
  exact aux_equal env _ _ h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

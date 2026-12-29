module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSameFunction
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEvalEqOfSame
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprTermsEval
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Trees that are the same function have the same value

A difference without a term is zero at every point; one operation on equal operands is equal.

## Inputs
* `f` – tree
* `g` – tree
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* `h` – the check of the trees holds

## Conclusion
* their values at every point are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.sameFunction_eval {f g : DynExpr 𝕋} (h : f.sameFunction n m g = true)
    (x : Vec ℝ n) (u : Vec ℝ m) : -- --- CONCL ---
    f.eval x u = g.eval x u := by -- --- PROOF ---
  -- equal as they are, or a difference that is zero
  have hpre : ∀ {a b : DynExpr 𝕋}, a.same b = true ∨ (DynExpr.sub a b).terms n m = some [] →
      a.eval x u = b.eval x u := fun h => by
    rcases h with h | h
    · exact DynExpr.eval_eq_of_same h x u
    · have := DynExpr.terms_eval x u _ h
      simp only [DynExpr.eval, List.map_nil, List.sum_nil] at this
      linarith
  induction f generalizing g with
  | zero | one | const | x | u =>
    unfold DynExpr.sameFunction at h
    exact hpre (by simpa using h)
  | add a c iha ihc | sub a c iha ihc | mul a c iha ihc | div a c iha ihc =>
    unfold DynExpr.sameFunction at h
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact hpre h
    · cases g <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
      simp only [DynExpr.eval, iha h.1, ihc h.2]
  -- one operand
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha =>
    unfold DynExpr.sameFunction at h
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact hpre h
    · cases g <;> simp only [Bool.false_eq_true] at h
      simp only [DynExpr.eval, iha h]
  | pow a k iha =>
    unfold DynExpr.sameFunction at h
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact hpre h
    · cases g <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      simp only [DynExpr.eval, iha h.1, h.2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

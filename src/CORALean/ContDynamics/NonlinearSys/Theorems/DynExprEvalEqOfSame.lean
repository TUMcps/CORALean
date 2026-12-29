module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSame
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprEval

@[expose] public section

/-!
# Trees of the same shape have the same value

By induction over the first tree.

## Inputs
* `a` – tree
* `b` – tree
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* `h` – they agree node by node

## Conclusion
* their values at the point are equal
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.eval_eq_of_same {a b : DynExpr 𝕋} (h : a.same b = true) (x : Vec ℝ n)
    (u : Vec ℝ m) : -- --- CONCL ---
    a.eval x u = b.eval x u := by -- --- PROOF ---
  induction a generalizing b with
  | zero | one => cases b <;> simp_all [DynExpr.same]
  | const c =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, Bool.false_eq_true] at h
    exact le_antisymm (toReal_le_of_le h.1) (toReal_le_of_le h.2)
  | x i | u i => cases b <;> simp_all [DynExpr.same]
  | add a c iha ihc | sub a c iha ihc | mul a c iha ihc | div a c iha ihc =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h.1, ihc h.2]
  -- one operand
  | neg a iha | sin a iha | cos a iha | exp a iha | sqrt a iha | log a iha | tan a iha
  | atan a iha =>
    cases b <;> simp only [DynExpr.same, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h]
  | pow a k iha =>
    cases b <;> simp only [DynExpr.same, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    simp only [DynExpr.eval, iha h.1, h.2]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

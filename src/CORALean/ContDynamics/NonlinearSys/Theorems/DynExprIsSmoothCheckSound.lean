module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsSmoothCheck
public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExprIsSmooth

@[expose] public section

/-!
# The fragment check is sound

A tree that `DynExpr.isSmoothCheck` accepts lies in the proved fragment `DynExpr.IsSmooth`: node
by node the same conditions, a coefficient's `toRat` reading back `j` making its `toReal` `j`
(`ToRat.toReal_toRat`).

## Inputs
* `e` – the tree

## Hypotheses
* `h` – the check accepts the tree

## Conclusion
* the tree lies in the fragment
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem DynExpr.isSmooth_of_isSmoothCheck {e : DynExpr 𝕋}
    (h : e.isSmoothCheck n m = true) : -- --- CONCL ---
    e.IsSmooth n m := by -- --- PROOF ---
  induction e with
  | zero | one | const _ => trivial
  | x i => simpa [DynExpr.isSmoothCheck, DynExpr.IsSmooth] using h
  | u j => simpa [DynExpr.isSmoothCheck, DynExpr.IsSmooth] using h
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [DynExpr.isSmoothCheck, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | sin a iha | cos a iha => exact iha h
  | exp a iha =>
    simp only [DynExpr.isSmoothCheck, Bool.and_eq_true] at h
    exact ⟨h.1, iha h.2⟩
  | pow a k iha =>
    simp only [DynExpr.isSmoothCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq] at h
    refine ⟨h.1.1, fun j hj => ?_, iha h.2⟩
    have hq := h.1.2 j (by omega)
    rw [← ToRat.toReal_toRat, hq]
    simp
  | div _ _ | sqrt _ | log _ | tan _ | atan _ => simp [DynExpr.isSmoothCheck] at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

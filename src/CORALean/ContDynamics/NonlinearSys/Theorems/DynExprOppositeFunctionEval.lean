module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprOppositeFunction
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprSameFunctionEval

@[expose] public section

/-!
# Opposite trees have opposite values

A sum without a term is zero at every point.

## Inputs
* `f` – tree
* `g` – tree
* `x` – state of the system
* `u` – input of the system

## Hypotheses
* `h` – the check of the trees holds

## Conclusion
* the value of one is the negative of the other's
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

theorem DynExpr.oppositeFunction_eval {f g : DynExpr 𝕋} (h : f.oppositeFunction n m g = true)
    (x : Vec ℝ n) (u : Vec ℝ m) : -- --- CONCL ---
    f.eval x u = -g.eval x u := by -- --- PROOF ---
  simp only [DynExpr.oppositeFunction, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · have := DynExpr.terms_eval x u _ h
    simp only [DynExpr.eval, List.map_nil, List.sum_nil] at this
    linarith
  -- a negated tree on either side
  · split at h
    · rw [DynExpr.eval, DynExpr.sameFunction_eval h x u]
    · simp at h
  · split at h
    · rw [DynExpr.eval, DynExpr.sameFunction_eval h x u, neg_neg]
    · simp at h

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

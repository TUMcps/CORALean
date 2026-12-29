module

public import CORALean.HybridDynamics.Operations.LevelSetCompactTrees
public import CORALean.HybridDynamics.Theorems.LevelSetMemOfTreesIff
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprSameFunctionEval

@[expose] public section

/-!
# Without a redundant constraint the level set is the same

Equal functions, or opposite ones, compare with zero in one way that is left.

## Inputs
* `cs` – trees and their comparisons

## Hypotheses
* none

## Conclusion
* the points are the same
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open CORALean.Real (CompOp)
open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.compactTrees_exact (cs : List (DynExpr 𝕋 × CompOp)) : -- --- CONCL ---
    (LevelSet.ofTrees n (compactTrees n cs)).toSet =
      (LevelSet.ofTrees n cs).toSet := by -- --- PROOF ---
  ext x
  rw [mem_ofTrees_iff, mem_ofTrees_iff]
  unfold LevelSet.compactTrees
  split
  swap
  · rfl
  rename_i f a g b
  split_ifs with hs ho hl
  -- one function
  · have he := DynExpr.sameFunction_eval le_rfl hs x (Fin.elim0 : Vec ℝ 0)
    split <;> rename_i h <;> cases a <;> cases b <;>
      simp_all [LevelSet.step_both, CompOp.holds, DynExpr.eval] <;> grind
  -- opposite ones
  · have he : f.eval x (Fin.elim0 : Vec ℝ 0) = -g.eval x (Fin.elim0 : Vec ℝ 0) :=
      DynExpr.sameFunction_eval le_rfl ho x _
    cases a <;> cases b <;> simp_all [CompOp.holds, DynExpr.eval] <;> grind
  · have he : f.eval x (Fin.elim0 : Vec ℝ 0) = -g.eval x (Fin.elim0 : Vec ℝ 0) :=
      DynExpr.sameFunction_eval le_rfl ho x _
    cases a <;> cases b <;> simp_all [CompOp.holds]
    grind
  · rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

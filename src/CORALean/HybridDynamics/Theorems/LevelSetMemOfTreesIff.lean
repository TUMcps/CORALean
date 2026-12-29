module

public import CORALean.HybridDynamics.Definitions.LevelSetOfTrees

@[expose] public section

/-!
# Membership in the level set of a list of trees

A point is in it if and only if it meets every constraint of the list.

## Inputs
* `cs` – trees and their comparisons
* `x` – point

## Hypotheses
* none

## Conclusion
* membership is every comparison
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open CORALean.Real (CompOp)
open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.mem_ofTrees_iff {cs : List (DynExpr 𝕋 × CompOp)} {x : Vec ℝ n} :
    x ∈ (LevelSet.ofTrees n cs).toSet ↔
      ∀ c ∈ cs, c.2.holds (c.1.eval x (Fin.elim0 : Vec ℝ 0)) := by
  refine ⟨fun h c hc => ?_, fun h i => h _ (List.getElem_mem i.isLt)⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact h ⟨i, hi⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

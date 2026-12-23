module

public import CORALean.HybridDynamics.Definitions.LevelSetOfTrees
public import CORALean.HybridDynamics.Operations.LevelSetContainsBoxFloat
public import CORALean.HybridDynamics.Theorems.LevelSetFunHanFloatMem

@[expose] public section

/-!
# A box that `LevelSet.containsBoxFloat` accepts lies in the level set

## Inputs
* `p` – tuning of the elementary functions
* `cs` – trees and their comparisons
* `B` – box

## Hypotheses
* `h` – the box is accepted

## Conclusion
* every point of the box satisfies every constraint
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.containsBoxFloat_sound {p : ℕ} {cs : List (DynExpr 𝕋 × CORALean.Real.CompOp)}
    {B : Interval (Vec 𝕋 n)} (h : LevelSet.containsBoxFloat p cs B = true) : -- --- CONCL ---
    B.toSet ⊆ (LevelSet.ofTrees n cs).toSet := by -- --- PROOF ---
  intro x hx
  suffices key : ∀ c ∈ cs, c.2.holds (c.1.eval x (Fin.elim0 : Vec ℝ 0)) from
    fun i => key _ (List.getElem_mem i.isLt)
  intro c hc
  have hi := List.all_eq_true.mp h c hc
  split at hi
  · simp at hi
  rename_i r hr
  obtain ⟨h1, h2⟩ := LevelSet.funHanFloat_mem hr hx
  split at hi <;> rename_i hop <;> rw [hop]
  · exact h2.trans ((toReal_le_of_le hi).trans_eq toReal_zero)
  · exact h2.trans_lt ((toReal_lt_of_ltStrict hi).trans_eq toReal_zero)
  · rw [Bool.and_eq_true] at hi
    exact le_antisymm (h2.trans ((toReal_le_of_le hi.1).trans_eq toReal_zero))
      ((toReal_zero.symm.trans_le (toReal_le_of_le hi.2)).trans h1)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

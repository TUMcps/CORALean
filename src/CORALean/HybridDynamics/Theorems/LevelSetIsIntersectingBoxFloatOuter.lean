module

public import CORALean.HybridDynamics.Definitions.LevelSetOfTrees
public import CORALean.HybridDynamics.Operations.LevelSetIsIntersectingBoxFloat
public import CORALean.HybridDynamics.Theorems.LevelSetFunHanFloatMem

@[expose] public section

/-!
# A box that `LevelSet.isIntersectingBoxFloat` refuses has no point of the level set

Some constraint is certain to fail on the whole box. A set in the box is disjoint as well.

## Inputs
* `p` – tuning of the elementary functions
* `tol` – tolerance
* `cs` – trees and their comparisons
* `B` – box

## Hypotheses
* `htol` – the tolerance is at least zero
* `h` – the box is refused

## Conclusion
* the box and the level set are disjoint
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

theorem LevelSet.isIntersectingBoxFloat_outer {p : ℕ} {tol : 𝕋}
    {cs : List (DynExpr 𝕋 × CORALean.Real.CompOp)} {B : Interval (Vec 𝕋 n)}
    (htol : 0 ≤ toReal tol)
    (h : LevelSet.isIntersectingBoxFloat p tol cs B = false) : -- --- CONCL ---
    Disjoint B.toSet (LevelSet.ofTrees n cs).toSet := by -- --- PROOF ---
  refine Set.disjoint_left.mpr fun x hx hL => ?_
  obtain ⟨c, hc, hi⟩ := List.all_eq_false.mp h
  obtain ⟨i, hlt, rfl⟩ := List.getElem_of_mem hc
  have hv : (cs[i].2).holds (cs[i].1.eval x _) := hL ⟨i, hlt⟩
  split at hi
  · simp at hi
  rename_i r hr
  obtain ⟨h1, h2⟩ := LevelSet.funHanFloat_mem hr hx
  -- the end of the range that refutes contradicts the comparison
  split at hi <;> rename_i hop <;> rw [hop] at hv <;>
    simp only [CORALean.Real.CompOp.holds, Bool.not_eq_true', Bool.not_eq_false,
      Bool.and_eq_true, not_and_or] at hv hi
  · linarith [toReal_lt_of_ltStrict hi]
  · have := toReal_le_of_le hi
    rw [toReal_zero] at this
    linarith
  · rcases hi with hi | hi
    · linarith [toReal_lt_of_ltStrict hi]
    · have := toReal_lt_of_ltStrict hi
      rw [toReal_neg] at this
      linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

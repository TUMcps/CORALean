module

public import CORALean.HybridDynamics.Operations.LevelSetIsequalTrees
public import CORALean.HybridDynamics.Theorems.LevelSetCompactTreesExact

@[expose] public section

/-!
# Level sets with the same constraints are equal

The matching pairs every constraint of either list with one that says the same.

## Inputs
* `cs` – trees and their comparisons
* `ds` – trees and their comparisons

## Hypotheses
* `h` – the check holds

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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Matched lists hold for the same points. -/
private theorem LevelSet.aux_matched {cs ds : List (DynExpr 𝕋 × CompOp)}
    (h : LevelSet.step_matched n cs ds = true) (x : Vec ℝ n) : -- --- CONCL ---
    (∀ c ∈ cs, c.2.holds (c.1.eval x (Fin.elim0 : Vec ℝ 0))) ↔
      ∀ d ∈ ds, d.2.holds (d.1.eval x (Fin.elim0 : Vec ℝ 0)) := by -- --- PROOF ---
  induction cs generalizing ds with
  | nil =>
    rw [LevelSet.step_matched, List.isEmpty_iff] at h
    simp [h]
  | cons c cs ih =>
    rw [LevelSet.step_matched] at h
    split at h
    swap
    · simp at h
    rename_i j hj
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    -- the pair says the same, the rest by induction
    have he := DynExpr.sameFunction_eval le_rfl hp.2 x (Fin.elim0 : Vec ℝ 0)
    have hperm : ds.Perm (ds[j] :: ds.eraseIdx j) := (List.getElem_cons_eraseIdx_perm hlt).symm
    rw [List.forall_mem_cons, ih h, he, hp.1]
    refine (List.forall_mem_cons
      (p := fun d : DynExpr 𝕋 × CompOp =>
        d.2.holds (d.1.eval x (Fin.elim0 : Vec ℝ 0)))).symm.trans ?_
    exact ⟨fun H d hd => H d (hperm.mem_iff.mp hd), fun H d hd => H d (hperm.mem_iff.mpr hd)⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem LevelSet.isequalTrees_exact {cs ds : List (DynExpr 𝕋 × CompOp)}
    (h : LevelSet.isequalTrees n cs ds = true) :
    (LevelSet.ofTrees n cs).toSet = (LevelSet.ofTrees n ds).toSet := by
  rw [← LevelSet.compactTrees_exact cs, ← LevelSet.compactTrees_exact ds]
  ext x
  rw [LevelSet.mem_ofTrees_iff, LevelSet.mem_ofTrees_iff]
  exact LevelSet.aux_matched h x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

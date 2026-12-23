module

public import CORALean.ContSet.Zonotope.Float.Operations.FilterOut
public import CORALean.ContSet.Zonotope.Float.Theorems.ContainsZonotopeSound
public import CORALean.ContSet.Zonotope.Float.Theorems.IsequalSound

@[expose] public section

/-!
# A deleted cell lies in a kept cell

A cell `Zonotope.filterOut` deletes lies, with its error box, in one cell that is kept. A cell goes
because a cell still there contains it; if that one goes later, a third contains both, and so on
until one stays. This is stronger than what the criterion of CORA gives
(`Real.Zonotope.filterOut_covered`, a cover by all the others, the deleted ones included).

Source: [1].

## Inputs
* `Zs` – cells
* `ind` – cell index

## Hypotheses
* `hout` – cell is deleted

## Conclusion
* deleted cell lies in a kept cell

## References

* [1] `contSet/@zonotope/filterOut.m`, CORA (Sep. 2025), by M. Althoff (2008). No paper behind the
      rule was confirmed.
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       10-October-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every cell lies in one that is not among the removed ones, whatever part of the list is done. -/
private lemma aux_covered (Zs : Fin m → Zonotope (Vec 𝕋 n)) {covered : Fin m → Fin m → Bool}
    (hcov : ∀ ind j, covered ind j = true → (Zs ind).toSet ⊆ (Zs j).toSet) (inds : List (Fin m))
    (ind : Fin m) : -- --- CONCL ---
    ∃ j ∉ Zonotope.step_filterOutRemoved covered inds, (Zs ind).toSet ⊆ (Zs j).toSet
      := by -- --- PROOF ---
  induction inds generalizing ind with
  | nil => exact ⟨ind, by simp [Zonotope.step_filterOutRemoved], subset_rfl⟩
  | cons i inds ih =>
    simp only [Zonotope.step_filterOutRemoved, List.foldr_cons] at ih ⊢
    generalize List.foldr _ _ inds = removed at ih ⊢
    split
    · -- `i` goes: what lay in it lies in the cell that contains it
      rename_i h
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      obtain ⟨j, ⟨hji, hj⟩, hij⟩ := h
      obtain ⟨k, hk, hsub⟩ := ih ind
      rcases eq_or_ne k i with rfl | hki
      · exact ⟨j, by simp [hji, hj], hsub.trans (hcov _ _ hij)⟩
      · exact ⟨k, by simp [hki, hk], hsub⟩
    · exact ih ind


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.filterOut_covered (Zs : Fin m → Zonotope (Vec 𝕋 n)) (ind : Fin m)
    (hout : ind ∉ Zonotope.filterOut Zs) : -- --- CONCL ---
    ∃ j ∈ Zonotope.filterOut Zs, j ≠ ind ∧ (Zs ind).toSet ⊆ (Zs j).toSet := by -- --- PROOF ---
  -- the test is a containment, so the induction over the list applies
  obtain ⟨j, hj, hsub⟩ := aux_covered Zs (covered := fun ind j => (Zs ind).isequal (Zs j) ||
    (Zs j).containsZonotope (Zs ind) (Zonotope.rightInvCandidate fun i k => (Zs j).G k i))
    (fun _ _ h => (Bool.or_eq_true _ _ ▸ h).elim (fun h => (Zonotope.isequal_sound h).subset)
      fun h => Zonotope.containsZonotope_sound h) (List.finRange m) ind
  have hmem : j ∈ Zonotope.filterOut Zs := by simpa [Zonotope.filterOut] using hj
  exact ⟨j, hmem, fun h => hout (h ▸ hmem), hsub⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

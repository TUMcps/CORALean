module

public import CORALean.ContSet.Zonotope.Real.Operations.TensorListsIsComplete
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Complete lists meet the conditions of the tensor product

The two conditions of `Zonotope.tensorMultiplication_outer`: as many rows as triples with every
triple among them is a bijection.

## Inputs
* `k` – number of generators
* `L` – permutation lists

## Hypotheses
* `h` – the lists are complete

## Conclusion
* a bijection, and equal columns only for reorderings
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.TensorLists.of_isComplete {k : ℕ} {L : Zonotope.TensorLists k}
    (h : L.isComplete = true) : -- --- CONCL ---
    (Function.Bijective fun p : Fin L.P => (L.perm p 0, L.perm p 1, L.perm p 2)) ∧
      ∀ p q, L.map p = L.map q →
        ({L.perm p 0, L.perm p 1, L.perm p 2} : Multiset (Fin k)) =
          {L.perm q 0, L.perm q 1, L.perm q 2} := by -- --- PROOF ---
  simp only [Zonotope.TensorLists.isComplete, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, true_and, Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hP, hs⟩, hm⟩ := h
  refine ⟨(Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [hP]⟩, fun p q hpq =>
    (hm p q).resolve_left (not_not.2 hpq)⟩
  -- every triple is a row
  rintro ⟨a, b, c⟩
  obtain ⟨p, ⟨ha, hb⟩, hc⟩ := hs a b c
  exact ⟨p, by simp [ha, hb, hc]⟩

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

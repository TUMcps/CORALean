module

public import CORALean.ContSet.PolyZonotope.Float.Operations.NonzeroIndepGens
public import CORALean.ContSet.PolyZonotope.Float.Theorems.MemNominalSet

@[expose] public section

/-!
# `PolyZonotope.nonzeroIndepGens` keeps the set

A dropped generator is zero entry by entry, both comparisons with zero being certified, so the sum
over the kept generators at the same coefficients is the sum over all.

## Inputs
* `pZ` – polynomial zonotope

## Hypotheses
* none

## Conclusion
* every point of `pZ` lies in the result
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Pointwise FloatOps SoundFloatArithmetic InflatedContSet

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.nonzeroIndepGens_outer (pZ : PolyZonotope (Vec 𝕋 n)) : -- --- CONCL ---
    pZ.toSet ⊆ pZ.nonzeroIndepGens.toSet := by -- --- PROOF ---
  rintro _ ⟨z, hz, e, he, rfl⟩
  obtain ⟨a, β, ha, hβ, hz⟩ := PolyZonotope.mem_nominalSet_iff.mp hz
  -- the generators kept, by their former indices
  set keep : Fin pZ.q → Bool := fun j =>
    !((List.finRange n).all fun i => le (pZ.GI j i) zero && le zero (pZ.GI j i)) with hkeep
  set ks : Array (Fin pZ.q) := (Array.ofFn id).filter keep with hks
  refine ⟨z, PolyZonotope.mem_nominalSet_iff.mpr
    ⟨a, fun j => β (ks[j.val]'j.isLt), ha, fun j => hβ _, fun i => ?_⟩, e, he, rfl⟩
  -- a dropped generator is zero
  have hzero : ∀ j : Fin pZ.q, keep j = false → toReal (pZ.GI j i) = 0 := by
    intro j hj
    simp only [hkeep, Bool.not_eq_false', List.all_eq_true, Bool.and_eq_true] at hj
    have h := hj i (List.mem_finRange i)
    have h1 := toReal_le_of_le h.1
    have h2 := toReal_le_of_le h.2
    rw [toReal_zero] at h1 h2
    exact le_antisymm h1 h2
  -- so the two sums agree
  have hsum : ∑ j : Fin ks.size, toReal (pZ.GI (ks[j.val]'j.isLt) i) * β (ks[j.val]'j.isLt)
      = ∑ j : Fin pZ.q, toReal (pZ.GI j i) * β j := by
    have hl : ks.toList = (List.finRange pZ.q).filter keep := by
      simp [hks, Array.toList_ofFn, List.ofFn_id]
    have h1 : ∑ j : Fin ks.size, toReal (pZ.GI (ks[j.val]'j.isLt) i) * β (ks[j.val]'j.isLt)
        = (ks.toList.map fun j => toReal (pZ.GI j i) * β j).sum := by
      rw [← Fin.sum_univ_getElem]
      refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
      simp [Array.getElem_toList]
    have hnd : ((List.finRange pZ.q).filter keep).Nodup := (List.nodup_finRange _).filter _
    rw [h1, hl, ← List.sum_toFinset _ hnd]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have : keep j = false := by
      simpa [List.mem_toFinset, List.mem_filter] using hj
    rw [hzero j this, zero_mul]
  rw [hz i]
  exact congrArg _ hsum.symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

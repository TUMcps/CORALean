module

public import CORALean.ContSet.Zonotope.Float.Theorems.FilterOutCovered

@[expose] public section

/-!
# The kept cells cover what all of them cover

The union of the cells `Zonotope.filterOut` keeps is the union of all the cells, error boxes
included: a deleted cell lies in a kept one (`Zonotope.filterOut_covered`). The criterion of CORA
does not have this property (`Real.Zonotope.filterOut_pair`: of two equal cells it keeps none).

Source: [1].

## Inputs
* `Zs` – cells

## Hypotheses
* none

## Conclusion
* the union of the kept cells is the union of the cells

## References

* [1] `contSet/@zonotope/filterOut.m`, CORA (Sep. 2025), by M. Althoff (2008). No paper behind the
      rule was confirmed.
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.filterOut_union (Zs : Fin m → Zonotope (Vec 𝕋 n)) : -- --- CONCL ---
    ⋃ ind ∈ Zonotope.filterOut Zs, (Zs ind).toSet = ⋃ ind, (Zs ind).toSet := by -- --- PROOF ---
  refine (Set.iUnion₂_subset fun ind _ =>
    Set.subset_iUnion (fun ind => (Zs ind).toSet) ind).antisymm
    (Set.iUnion_subset fun ind => ?_)
  -- a cell is kept, or lies in a kept one
  by_cases h : ind ∈ Zonotope.filterOut Zs
  · exact Set.subset_iUnion₂ (s := fun ind (_ : ind ∈ Zonotope.filterOut Zs) => (Zs ind).toSet)
      ind h
  · obtain ⟨j, hj, -, hsub⟩ := Zonotope.filterOut_covered Zs ind h
    exact hsub.trans
      (Set.subset_iUnion₂ (s := fun ind (_ : ind ∈ Zonotope.filterOut Zs) => (Zs ind).toSet) j hj)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

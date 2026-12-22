module

public import CORALean.ContSet.SetIntersection.Theorems.Basic
public import CORALean.ContSet.ZonoBundle.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# `ZonoBundle.ofList` is the intersection of the list

## Inputs
* `Zs` – zonotopes
* `x` – point

## Hypotheses
* none

## Conclusion
* a point is in the bundle exactly if it is in every zonotope of the list
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The points of the bundle are those of every zonotope of the list. -/
theorem ZonoBundle.mem_ofList_iff (Zs : List (Zonotope (Vec 𝕋 n))) {x : Vec ℝ n} : -- --- CONCL ---
    x ∈ (ZonoBundle.ofList Zs).toSet ↔ ∀ Z ∈ Zs, x ∈ Z.toSet := by -- --- PROOF ---
  refine Iff.trans SetIntersection.mem_toSet_ofFn ⟨fun h Z hZ => ?_, fun h i => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hZ
    have := h ⟨j, by simpa [ZonoBundle.ofList] using hj⟩
    simp only [ZonoBundle.ofList, Fin.getElem_fin, List.getElem_toArray, List.getElem_map,
      Zonotope.materialise_eq] at this
    exact this
  · have hi : i.1 < Zs.length := by have := i.2; simpa [ZonoBundle.ofList] using this
    simp only [ZonoBundle.ofList, Fin.getElem_fin, List.getElem_toArray, List.getElem_map,
      Zonotope.materialise_eq]
    exact h _ (List.getElem_mem hi)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.IntersectionExact
public import CORALean.ContSet.ZonoBundle.Float.Operations.BoxMeet

@[expose] public section

/-!
# A point in the box of every member is in the box of the bundle

## Inputs
* `f` – box of a member
* `zB` – bundle
* `y` – point

## Hypotheses
* `hk` – the bundle has a member
* `hy` – the point lies in the box of every member

## Conclusion
* the point lies in the box of the bundle
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- A point of the boxes of every member lies in the box of the bundle. -/
theorem ZonoBundle.mem_boxMeet (f : Zonotope (Vec 𝕋 n) → Interval (Vec 𝕋 m))
    {zB : ZonoBundle (Vec 𝕋 n)} (hk : 0 < zB.k) {y : Vec ℝ m}
    (hy : ∀ i, y ∈ (f (zB.Z i)).toSet) : -- --- CONCL ---
    y ∈ (zB.boxMeet f).toSet := by -- --- PROOF ---
  have hfold : ∀ (Is : List (Interval (Vec 𝕋 m))) (J : Interval (Vec 𝕋 m)), y ∈ J.toSet →
      (∀ I ∈ Is, y ∈ I.toSet) →
      y ∈ (Is.foldl (fun J K => (J.intersection K).materialise) J).toSet := by
    intro Is
    induction Is with
    | nil => exact fun J hJ _ => hJ
    | cons I Is ih =>
      intro J hJ hI
      refine ih _ ?_ fun I' hI' => hI I' (List.mem_cons_of_mem _ hI')
      dsimp only
      rw [Interval.materialise_eq, Interval.intersection_exact]
      exact ⟨hJ, hI I List.mem_cons_self⟩
  have hall : ∀ I ∈ (List.ofFn zB.Z).map fun Z => (f Z).materialise, y ∈ I.toSet := by
    intro I hI
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hI
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hZ
    rw [Interval.materialise_eq]
    exact hy i
  -- the bundle has a member, so the list of boxes is not empty
  unfold ZonoBundle.boxMeet
  split
  · rename_i h
    have := congrArg List.length h
    simp at this
    omega
  · rename_i I Is h
    rw [h] at hall
    exact hfold Is I (hall I List.mem_cons_self) fun I' hI' => hall I' (List.mem_cons_of_mem _ hI')

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

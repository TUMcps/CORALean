module

public import CORALean.ContSet.Polygon.Float.Operations.GetRegions
public import CORALean.ContSet.Polygon.Float.Theorems.IsDisjointSound

@[expose] public section

/-!
# The regions of a polygon make it up, and no two of them meet

## Inputs
* `P` – polygon

## Hypotheses
* none

## Conclusion
* the union of the regions is the polygon, and any two regions are disjoint
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- No piece of one group meets a piece of the other. -/
private def aux_Apart (g h : List (ℕ × VPolytope (Vec 𝕋 2))) : Prop :=
  ∀ a ∈ g, ∀ b ∈ h, Disjoint (ContSetLike.toSet a.2) (ContSetLike.toSet b.2 : Set (Vec ℝ 2))

private theorem aux_Apart_symm {g h : List (ℕ × VPolytope (Vec 𝕋 2))}
    (e : aux_Apart g h) : aux_Apart h g := fun a ha b hb => (e b hb a ha).symm

/-- A step keeps the pieces. -/
private theorem aux_perm (groups : List (List (ℕ × VPolytope (Vec 𝕋 2))))
    (p : ℕ × VPolytope (Vec 𝕋 2)) : -- --- CONCL ---
    (Polygon.step_region groups p).flatten.Perm (groups.flatten ++ [p]) := by -- --- PROOF ---
  unfold Polygon.step_region
  extract_lets apart
  rw [List.flatten_cons, List.append_assoc]
  refine (List.Perm.append_left _ (List.perm_append_comm)).trans ?_
  rw [← List.append_assoc, ← List.flatten_append]
  refine List.Perm.append_right _ (List.Perm.flatten ?_)
  have := List.filter_append_perm (fun g => !apart g) groups
  simpa only [Bool.not_not] using this

private theorem aux_fold_perm (l : List (ℕ × VPolytope (Vec 𝕋 2)))
    (groups : List (List (ℕ × VPolytope (Vec 𝕋 2)))) : -- --- CONCL ---
    (l.foldl Polygon.step_region groups).flatten.Perm (groups.flatten ++ l) := by -- --- PROOF ---
  induction l generalizing groups with
  | nil => simp
  | cons p l ih =>
    refine (ih _).trans (((aux_perm groups p).append_right l).trans ?_)
    simp

/-- A step keeps the groups apart. -/
private theorem aux_step_apart {groups : List (List (ℕ × VPolytope (Vec 𝕋 2)))}
    (h : groups.Pairwise aux_Apart) (p : ℕ × VPolytope (Vec 𝕋 2)) : -- --- CONCL ---
    (Polygon.step_region groups p).Pairwise aux_Apart := by -- --- PROOF ---
  unfold Polygon.step_region
  extract_lets apart
  refine List.pairwise_cons.mpr ⟨fun g hg => ?_, h.filter _⟩
  obtain ⟨hgm, hga⟩ := List.mem_filter.mp hg
  intro a ha b hb
  -- a member of the new group is a member of a merged group, or the new piece
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨f, hf, haf⟩ := List.mem_flatten.mp ha
    obtain ⟨hfm, hfa⟩ := List.mem_filter.mp hf
    have hne : f ≠ g := fun e => by
      subst e
      simp [hga] at hfa
    have : Std.Symm (aux_Apart (𝕋 := 𝕋)) := ⟨fun _ _ => aux_Apart_symm⟩
    exact h.forall hfm hgm hne a haf b hb
  -- the new piece against a group that was left: the test proved them disjoint
  · rw [List.mem_singleton.mp ha]
    have hd := List.all_eq_true.mp hga b hb
    have := Polygon.isDisjoint_sound hd
    refine (Set.disjoint_of_subset ?_ ?_ this).symm
    · intro x hx
      exact SetUnion.mem_toSet.mpr ⟨b.2, List.mem_singleton_self _, hx⟩
    · intro x hx
      exact SetUnion.mem_toSet.mpr ⟨p.2, List.mem_singleton_self _, hx⟩

private theorem aux_fold_apart (l : List (ℕ × VPolytope (Vec 𝕋 2)))
    {groups : List (List (ℕ × VPolytope (Vec 𝕋 2)))} (h : groups.Pairwise aux_Apart) :
    (l.foldl Polygon.step_region groups).Pairwise aux_Apart := by
  induction l generalizing groups with
  | nil => exact h
  | cons p l ih => exact ih (aux_step_apart h p)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Polygon.getRegions_sound (P : Polygon 𝕋) : -- --- CONCL ---
    (⋃ R ∈ P.getRegions, ContSetLike.toSet R) = (ContSetLike.toSet P : Set (Vec ℝ 2)) ∧
      P.getRegions.Pairwise fun R S =>
        Disjoint (ContSetLike.toSet R) (ContSetLike.toSet S : Set (Vec ℝ 2)) := by -- --- PROOF ---
  -- the grouped pieces are the pieces, rearranged, and the groups stay apart through the sorts
  unfold Polygon.getRegions
  extract_lets indexed groups sorted first ordered
  have hsorted : sorted.flatten.Perm groups.flatten := by
    show (groups.map _).flatten.Perm groups.flatten
    induction groups with
    | nil => exact List.Perm.refl _
    | cons g l ih => exact (List.mergeSort_perm g _).append ih
  have hperm : ordered.flatten.Perm indexed := by
    refine ((List.mergeSort_perm sorted _).flatten).trans (hsorted.trans ?_)
    simpa using aux_fold_perm indexed []
  have hapart : ordered.Pairwise aux_Apart := by
    have : Std.Symm (aux_Apart (𝕋 := 𝕋)) := ⟨fun _ _ => aux_Apart_symm⟩
    refine (List.mergeSort_perm sorted _).symm.pairwise ?_ (fun e => aux_Apart_symm e)
    show (groups.map _).Pairwise aux_Apart
    refine List.pairwise_map.mpr ((aux_fold_apart indexed List.Pairwise.nil).imp fun e => ?_)
    intro a ha b hb
    exact e a ((List.mergeSort_perm _ _).mem_iff.mp ha) b ((List.mergeSort_perm _ _).mem_iff.mp hb)
  -- dropping the numbers gives the pieces back
  have hidx : indexed.map (·.2) = P.sets := by
    show (P.sets.zipIdx.map _).map _ = _
    rw [List.map_map]
    exact List.zipIdx_map_fst 0 P.sets
  -- the union: the same pieces; disjointness: from the groups
  constructor
  · ext x
    simp only [Set.mem_iUnion, exists_prop, List.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hx⟩
      obtain ⟨s, hs, hxs⟩ := SetUnion.mem_toSet.mp hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      have : a ∈ indexed := hperm.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, ha⟩)
      exact SetUnion.mem_toSet.mpr ⟨a.2, hidx ▸ List.mem_map_of_mem this, hxs⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := SetUnion.mem_toSet.mp hx
      rw [← hidx] at hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp (hperm.mem_iff.mpr ha)
      exact ⟨_, ⟨g, hg, rfl⟩, SetUnion.mem_toSet.mpr ⟨a.2, List.mem_map_of_mem hag, hxs⟩⟩
  -- two regions: a common point would lie in two pieces that are apart
  · refine List.pairwise_map.mpr (hapart.imp fun e => ?_)
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨s, hs, hxs⟩ := SetUnion.mem_toSet.mp hx
    obtain ⟨t, ht, hyt⟩ := SetUnion.mem_toSet.mp hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    exact Set.disjoint_left.mp (e a ha b hb) hxs hyt

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

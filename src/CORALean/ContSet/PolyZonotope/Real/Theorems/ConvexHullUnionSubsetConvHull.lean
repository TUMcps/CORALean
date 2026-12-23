module

public import CORALean.ContSet.PolyZonotope.Real.Operations.ConvHull
public import CORALean.ContSet.PolyZonotope.Real.Theorems.CombinationsOuter
public import CORALean.ContSet.PolyZonotope.Real.Theorems.PointMemToSet
public import CORALean.Global.ConvexHullFewPoints
public import CORALean.ContSet.Zonotope.Real.Theorems.LinCombOuter
public import CORALean.ContSet.Zonotope.Real.Theorems.Convex

@[expose] public section

/-!
# `convHull` contains the convex hull of both operands

A point of either operand is a point of its dependent part plus one of its zero-centered independent
zonotope. The hull of the union of the two parts is on the segments between combinations of
`max n 2` points of each (`exists_few_mem_convexHull_union`), which `PolyZonotope.combinations` and
`linComb` hold; the two zonotopes are in `enclose(Z1, Z2)`, which is convex. So the union is in
a sum of two convex sets, and so is its hull.

## Inputs
* `pZ₁` – first polynomial zonotope
* `pZ₂` – second polynomial zonotope

## Hypotheses
* none

## Conclusion
* the hull of the union is contained in the result
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Pointwise

variable {n : ℕ} {α : Type} [AddCommGroup α] [Module ℝ α]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Where `R` has no independent generators, a point of `R` and a point of a zero-centered zonotope
add to a point of `R` with the zonotope's generators in its independent block. -/
private theorem PolyZonotope.aux_replaceGI_mem (R : PolyZonotope α) (hq : R.q = 0) (Z : Zonotope α)
    (hc : Z.c = 0) {d z : α} (hd : d ∈ R.toSet) (hz : z ∈ Z.toSet) : -- --- CONCL ---
    d + z ∈ ({ R with q := Z.h, GI := Z.G } : PolyZonotope α).toSet := by -- --- PROOF ---
  haveI : IsEmpty (Fin R.q) := by rw [hq]; infer_instance
  obtain ⟨a, -, ha, -, rfl⟩ := hd
  obtain ⟨β, hβ, rfl⟩ := hz
  refine ⟨a, β, ha, hβ, ?_⟩
  simp only [hc, zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- A zero-centered zonotope is in the chords with another one. -/
private theorem PolyZonotope.aux_mem_linComb_left {Z₁ Z₂ : Zonotope α} (h₂ : (0 : α) ∈ Z₂.toSet)
    {z : α} (hz : z ∈ Z₁.toSet) : z ∈ (Z₁.linComb Z₂).toSet :=
  Zonotope.linComb_outer Z₁ Z₂ ⟨z, hz, 0, h₂, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

private theorem PolyZonotope.aux_mem_linComb_right {Z₁ Z₂ : Zonotope α}
    (h₁ : (0 : α) ∈ Z₁.toSet) {z : α} (hz : z ∈ Z₂.toSet) : z ∈ (Z₁.linComb Z₂).toSet :=
  Zonotope.linComb_outer Z₁ Z₂ ⟨0, h₁, z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩


/-- The segments between the combinations of the points of two sets. -/
private theorem PolyZonotope.aux_hull (A B : PolyZonotope (Vec ℝ n)) (hA : A.toSet.Nonempty)
    (hB : B.toSet.Nonempty) : -- --- CONCL ---
    convexHull ℝ (A.toSet ∪ B.toSet)
      ⊆ ((A.combinations (max n 2)).linComb (B.combinations (max n 2))).toSet := by -- --- PROOF ---
  intro x hx
  obtain ⟨s, t, hs, ht, hs', ht', y, hy, z, hz, a, b, ha, hb, hab, rfl⟩ :=
    exists_few_mem_convexHull_union hA hB le_rfl hx
  exact PolyZonotope.linComb_outer _ _ ⟨y, (A.combinations_outer _).1 s hs hs' hy, z,
    (B.combinations_outer _).1 t ht ht' hz, a, ⟨ha, by linarith⟩,
    by rw [show 1 - a = b by linarith]⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem PolyZonotope.convexHull_union_subset_convHull
    (pZ₁ pZ₂ : PolyZonotope (Vec ℝ n)) : -- --- CONCL ---
    convexHull ℝ (pZ₁.toSet ∪ pZ₂.toSet) ⊆ (pZ₁.convHull pZ₂).toSet := by -- --- PROOF ---
  -- the dependent parts, the independent zonotopes
  set A := pZ₁.noIndep with hA
  set B := pZ₂.noIndep with hB
  set Z₁ : Zonotope (Vec ℝ n) := ⟨pZ₁.q, 0, pZ₁.GI⟩ with hZ₁
  set Z₂ : Zonotope (Vec ℝ n) := ⟨pZ₂.q, 0, pZ₂.GI⟩ with hZ₂
  have h0 : (0 : Vec ℝ n) ∈ Z₁.toSet ∧ (0 : Vec ℝ n) ∈ Z₂.toSet :=
    ⟨⟨fun _ => 0, fun _ => by simp, by simp [hZ₁]⟩, ⟨fun _ => 0, fun _ => by simp, by simp [hZ₂]⟩⟩
  have hcZ : (Z₁.linComb Z₂).c = 0 := by simp [Zonotope.linComb, hZ₁, hZ₂]
  have hq : ((A.combinations (max n 2)).linComb (B.combinations (max n 2))).q = 0 := by
    show (A.combinations _).q + (B.combinations _).q = 0
    rw [(A.combinations_outer _).2 rfl, (B.combinations_outer _).2 rfl]
  -- the union is in the hull of the dependent parts plus the enclosing zonotope
  have hsub : pZ₁.toSet ∪ pZ₂.toSet
      ⊆ convexHull ℝ (A.toSet ∪ B.toSet) + (Z₁.linComb Z₂).toSet := by
    rintro x (⟨a, β, ha, hβ, rfl⟩ | ⟨a, β, ha, hβ, rfl⟩)
    · exact ⟨A.point a, subset_convexHull ℝ _ (Or.inl (A.point_mem_toSet ha)), _,
        PolyZonotope.aux_mem_linComb_left h0.2 ⟨β, hβ, (zero_add _).symm⟩, rfl⟩
    · exact ⟨B.point a, subset_convexHull ℝ _ (Or.inr (B.point_mem_toSet ha)), _,
        PolyZonotope.aux_mem_linComb_right h0.1 ⟨β, hβ, (zero_add _).symm⟩, rfl⟩
  refine (convexHull_min hsub ((convex_convexHull ℝ _).add (Zonotope.convex_toSet _))).trans ?_
  rintro _ ⟨d, hd, z, hz, rfl⟩
  exact PolyZonotope.aux_replaceGI_mem _ hq _ hcZ (PolyZonotope.aux_hull A B
    ⟨_, A.point_mem_toSet (a := fun _ => 0) fun _ => by simp⟩
    ⟨_, B.point_mem_toSet (a := fun _ => 0) fun _ => by simp⟩ hd) hz

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

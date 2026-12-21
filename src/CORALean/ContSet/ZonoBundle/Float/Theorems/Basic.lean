module

public import CORALean.ContSet.SetIntersection.Theorems.MemberwiseImageExact
public import CORALean.ContSet.SetIntersection.Theorems.MemberwiseOuter
public import CORALean.ContSet.SetIntersection.Theorems.PairwiseOuter
public import CORALean.ContSet.ZonoBundle.Float.Operations.Materialise
public import CORALean.ContSet.ZonoBundle.Float.Operations.Mtimes
public import CORALean.ContSet.ZonoBundle.Float.Operations.Plus
public import CORALean.ContSet.ZonoBundle.Float.Operations.Project
public import CORALean.ContSet.ZonoBundle.Float.Operations.Reduce
public import CORALean.ContSet.ZonoBundle.Float.Operations.ReduceCombined
public import CORALean.ContSet.ZonoBundle.Float.Operations.Reindex
public import CORALean.ContSet.ZonoBundle.Float.Theorems.EnclosingParallelotopeOuter
public import CORALean.ContSet.ZonoBundle.Float.ZonoBundle
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic
public import CORALean.ContSet.Zonotope.Float.Theorems.MtimesOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.PlusOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ProjectOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReindexExact

@[expose] public section

/-!
# `ContSet/ZonoBundle/Float/Theorems`: small declarations

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ===============================  `ZonoBundle.materialise_eq`  ================================ --
-- Authors:       Claude Opus 5
-- Written:       07-September-2026
-- Last update:   14-October-2026
-- Reviewed:      ---

omit [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] in
/-- `materialise` is the identity: it changes only what running the definition costs. -/
@[simp] theorem ZonoBundle.materialise_eq (zB : ZonoBundle (Vec 𝕋 n)) : zB.materialise = zB := by
  simp [ZonoBundle.materialise]


-- ================================  `ZonoBundle.mtimes_outer`  ================================= --
-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Member-wise: the image of an intersection lies in the intersection of the images. -/
theorem ZonoBundle.mtimes_outer {m : ℕ} (M : Mat 𝕋 m n) (zB : ZonoBundle (Vec 𝕋 n)) :
    (toRealMat M *ᵥ ·) '' zB.toSet ⊆ (ZonoBundle.mtimes M zB).toSet :=
  SetIntersection.memberwise_outer _ Set.monotone_image fun i =>
    ⟨i, Zonotope.mtimes_outer M (zB.Z i)⟩


-- =================================  `ZonoBundle.plus_outer`  ================================== --
-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Every pair of members is summed, so the sum of the intersections lies in the result. -/
theorem ZonoBundle.plus_outer (zB₁ zB₂ : ZonoBundle (Vec 𝕋 n)) :
    zB₁.toSet + zB₂.toSet ⊆ (zB₁.plus zB₂).toSet :=
  SetIntersection.pairwise_outer (· + ·) (fun _ _ _ _ => Set.add_subset_add) fun p =>
    ⟨(finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2, Zonotope.plus_outer _ _⟩


-- ================================  `ZonoBundle.project_outer`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Projecting an intersection loses, so this is an enclosure only. -/
theorem ZonoBundle.project_outer {m : ℕ} (zB : ZonoBundle (Vec 𝕋 n)) (dims : Fin m → Fin n) :
    (fun x k => x (dims k)) '' zB.toSet ⊆ (zB.project dims).toSet :=
  SetIntersection.memberwise_outer _ Set.monotone_image fun i =>
    ⟨i, Zonotope.project_outer (zB.Z i) dims⟩


-- ================================  `ZonoBundle.reduce_outer`  ================================= --
-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- Each member is replaced by an enclosure of it. -/
theorem ZonoBundle.reduce_outer (zB : ZonoBundle (Vec 𝕋 n)) (o : ℕ) :
    zB.toSet ⊆ (zB.reduce o).toSet :=
  SetIntersection.memberwise_outer id monotone_id fun i => ⟨i, Zonotope.reduce_outer (zB.Z i) o⟩


-- ============================  `ZonoBundle.reduceCombined_outer`  ============================= --
-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---

/-- `enclosingParallelotope_outer` at the selected basis, which holds at any basis. -/
theorem ZonoBundle.reduceCombined_outer (zB : ZonoBundle (Vec 𝕋 n)) (hk : 0 < zB.k) :
    zB.toSet ⊆ (zB.reduceCombined hk).toSet :=
  ZonoBundle.enclosingParallelotope_outer zB hk _


-- ================================  `ZonoBundle.reindex_exact`  ================================ --
-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- A permutation of the coordinates loses nothing. -/
theorem ZonoBundle.reindex_exact {m : ℕ} (e : Fin m ≃ Fin n) (zB : ZonoBundle (Vec 𝕋 n)) :
    (ZonoBundle.reindex e zB).toSet = reindexLin e '' zB.toSet :=
  SetIntersection.memberwise_image_exact (reindexLin e) (reindexLin_bijective e) fun i =>
    Zonotope.reindex_exact e (zB.Z i)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.SetIntersection.Theorems.Basic
public import CORALean.ContSet.ZonoBundle.Float.Operations.Shrink
public import CORALean.ContSet.ZonoBundle.Float.Theorems.EnclosingParallelotopeOuter
public import CORALean.ContSet.Zonotope.Float.Theorems.ReduceMethCOuter

@[expose] public section

/-!
# `ZonoBundle.shrink` encloses the bundle

A point of the bundle is in every reduced member (`Zonotope.reduceMethC_outer`), so in their
bundle, and each new member encloses that bundle (`enclosingParallelotope_outer`).

## Inputs
* `zB` – float zonotope bundle

## Hypotheses
* `hk` – the bundle has a member

## Conclusion
* the bundle is contained in the shrunk bundle
-/

-- Authors:       Claude Opus 5.5
-- Written:       12-October-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Parallelotopes around a bundle enclose it together. -/
private theorem aux_parallelotopes (P : ZonoBundle (Vec 𝕋 n)) (hk : 0 < P.k) {k : ℕ}
    (Γ : Fin k → Mat 𝕋 n n) :
    P.toSet ⊆ (⟨k, fun i => P.enclosingParallelotope hk (Γ i)⟩ :
      ZonoBundle (Vec 𝕋 n)).toSet := fun _ hx =>
  SetIntersection.mem_toSet_ofFn.mpr fun i => ZonoBundle.enclosingParallelotope_outer P hk (Γ i) hx


-- =======================================  MAIN THEOREM  ======================================= --

theorem ZonoBundle.shrink_outer (zB : ZonoBundle (Vec 𝕋 n)) (hk : 0 < zB.k) : -- --- CONCL ---
    zB.toSet ⊆ (zB.shrink hk).toSet := by -- --- PROOF ---
  -- the bundle of the reduced members, stored
  have hP : zB.toSet ⊆ (⟨zB.k, fun i => Zonotope.reduceMethC (zB.Z i) 1⟩ :
      ZonoBundle (Vec 𝕋 n)).materialise.toSet := by
    rw [ZonoBundle.materialise_eq]
    exact fun x hx => SetIntersection.mem_toSet_ofFn.mpr fun i =>
      Zonotope.reduceMethC_outer _ 1 (SetIntersection.mem_toSet_ofFn.mp hx i)
  -- every new member is a parallelotope around it
  unfold ZonoBundle.shrink
  refine hP.trans (Set.Subset.trans ?_
    (congrArg (fun B : ZonoBundle (Vec 𝕋 n) => B.toSet) (ZonoBundle.materialise_eq _)).ge)
  exact aux_parallelotopes (ZonoBundle.materialise
    ⟨zB.k, fun i => Zonotope.reduceMethC (zB.Z i) 1⟩) hk _

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

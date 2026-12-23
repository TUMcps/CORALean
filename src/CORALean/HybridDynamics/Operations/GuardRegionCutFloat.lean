module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_Zonotope
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_PolyZonotope
public import CORALean.ContSet.HPolytope.Float.Operations.FirstEquality
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.GuardRegion
public import CORALean.HybridDynamics.Operations.GuardCutFloat
public import CORALean.HybridDynamics.Operations.LevelSetIntersectSound

@[expose] public section

/-!
# `GuardRegion.cutFloat`: the part of a crossing in the guard, a polynomial zonotope

For a polytope, the zonotopes of the sets are cut as bundles are (`Location.guardCutFloat`), and the
first member of the result is taken. For a level set, CORA's `guardIntersect_levelSet`: the boxes of
the sets are joined, contracted by the equalities (`tightenDomainFloat`), and the level set of the
first equality is expanded over the box (`intersectSoundFloat`), which solves it for one state as a
polynomial of the others. Without an equality the cut is the box.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `tol` – tolerance of a point on the level set
* `order` – order of equal exponent columns
* `method` – intersection with a polytope
* `basis` – bases of a crossing of a polytope, from the normal of its first equality and the sets
* `G` – guard
* `R₀` – first set of the crossing
* `Rs` – other sets of the crossing

## Output
* the set, or none for a certainly empty cut; none at the outer level where a polytope is not cut
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {n : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The cut by a polytope: the first member of the bundle. -/
@[step_of GuardRegion.cutFloat]
def GuardRegion.step_cutPolytope (method : GuardMethod)
    (basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n))
    (P : HPolytope 𝕋 (Vec 𝕋 n)) (R₀ : PolyZonotope (Vec 𝕋 n)) (Rs : List (PolyZonotope (Vec 𝕋 n))) :
    Option (Option (PolyZonotope (Vec 𝕋 n))) :=
  let bundle := fun S : PolyZonotope (Vec 𝕋 n) => ZonoBundle.ofList [S.zonotopeFold.materialise]
  let Bs := (R₀ :: Rs).map bundle
  match Location.guardCutFloat method (basis (P.firstEquality?.map Prod.fst) Bs) (bundle R₀)
      (Rs.map bundle) P with
  | none => none
  | some none => some none                                          -- a certainly empty cut
  | some (some zB) =>
    if h : 0 < zB.k then some (some (zB.Z ⟨0, h⟩).polyZonotope.materialise) else none

/-- The cut by a level set over the box `B` of the crossing: none if certainly empty. -/
@[step_of GuardRegion.cutFloat]
def GuardRegion.step_cutLevel (p k roots : ℕ) (tol : 𝕋) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (cs : List (DynExpr 𝕋 × Bool)) (B : Interval (Vec 𝕋 n)) : Option (PolyZonotope (Vec 𝕋 n)) :=
  let set := fun I : Interval (Vec 𝕋 n) => I.zonotope.polyZonotope.materialise
  let eqs := (cs.filter Prod.snd).map Prod.fst                      -- the equalities
  match Float.LevelSet.tightenDomainFloat p k roots eqs B with
  | none => none
  | some B' => match eqs with
    | [] => some (set B')
    | f :: _ => match Float.LevelSet.intersectSoundFloat p k roots f tol order (set B') with
      | none => none
      | some (.inl I) => some (set I)
      | some (.inr S) => some S.materialise


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The part of the union of the sets `R₀ :: Rs` in the guard. -/
def GuardRegion.cutFloat (p k roots : ℕ) (tol : 𝕋) (order : ℕ → Array (Array ℕ) → Array ℕ)
    (method : GuardMethod)
    (basis : Option (Vec 𝕋 n) → List (ZonoBundle (Vec 𝕋 n)) → List (Mat 𝕋 n n))
    (G : GuardRegion 𝕋 n) (R₀ : PolyZonotope (Vec 𝕋 n)) (Rs : List (PolyZonotope (Vec 𝕋 n))) :
    Option (Option (PolyZonotope (Vec 𝕋 n))) :=
  match G with
  | .polytope P => GuardRegion.step_cutPolytope method basis P R₀ Rs
  | .level cs =>
    let box := fun S : PolyZonotope (Vec 𝕋 n) => S.zonotopeFold.materialise.interval.materialise
    some (GuardRegion.step_cutLevel p k roots tol order cs
      (Interval.orList (box R₀) (Rs.map box)).materialise)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

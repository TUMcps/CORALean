module

public import CORALean.ContSet.ConZonotope.Float.Operations.IntersectHPolytope
public import CORALean.ContSet.ConZonotope.Float.Operations.RescaleIterFloat
public import CORALean.ContSet.Conversion.Float.Operations.Basic
public import CORALean.ContSet.Conversion.Float.Operations.ZonoBundle_to_ConZonotope
public import CORALean.ContSet.HPolytope.Float.Operations.FirstEquality
public import CORALean.ContSet.ZonoBundle.Float.Instances
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.ZonoBundle.Float.Operations.BoxMeet
public import CORALean.ContSet.ZonoBundle.Float.Operations.Basic
public import CORALean.HybridDynamics.Definitions.GuardMethod
public import CORALean.HybridDynamics.Operations.GuardIntersectNondetHFloat
public import CORALean.HybridDynamics.Operations.ZonoGirardBoxFloat

@[expose] public section

/-!
# `Location.guardCutFloat`

CORA's `guardIntersect` for the bundles of one crossing: the part of their union in the guard, one
member per basis `B`, `B box` plus the box of `(I - B Bᵀ) x` (`Location.orthDefectFloat`). In a
basis, a set is boxed by the intersection of its members' boxes, and these boxes are joined, the
empty ones left out (ends crossed by rounding are swapped); an empty member empties the crossing:
* `zonoGirard`: the members cut by the guard's hyperplane, by duality; for a guard with more rows
  the result is cut by all of them, its factors bounded once (`ConZonotope.rescaleIterFloat`).
* `nondet`: the sets boxed, the member cut by the guard and boxed again.
* `conZonotope`: every set, reduced to `order`, cut by the guard and boxed.

## Inputs
* `method` – guard intersection
* `Bs` – bases
* `R₀` – first set of the crossing
* `Rs` – other sets of the crossing
* `guard` – guard

## Output
* the bundle, or none for a certainly empty cut; none at the outer level for a bundle without
  members, or for `zonoGirard` at a guard without an equality row
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- A box whose ends cross by no more than `2⁻⁴⁰` of its largest entry, these ends swapped: at
rounding to nearest a degenerate direction may end so, and must not make the cut empty. -/
@[step_of Location.guardCutFloat]
def Location.step_cutClose (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  let tol := mulUp (half^[40] FloatOps.one)
    (maximumOver fun i => maximum (absolute (I.inf i)) (absolute (I.sup i)))
  let swap := fun i => ltStrict (I.sup i) (I.inf i) && le (subUp (I.inf i) (I.sup i)) tol
  (⟨fun i => if swap i then I.sup i else I.inf i,
    fun i => if swap i then I.inf i else I.sup i⟩ : Interval (Vec 𝕋 n)).materialise

/-- The boxes of the sets joined, those that are certainly empty left out; none if all are. -/
@[step_of Location.guardCutFloat]
def Location.step_cutJoin (Is : List (Interval (Vec 𝕋 n))) : Option (Interval (Vec 𝕋 n)) :=
  match (Is.map Location.step_cutClose).filter fun I => !I.representsa_emptySet with
  | [] => none
  | I :: Is => some (Interval.orList I Is)

/-- The member of a basis: its box mapped back, plus the defect of the basis over `X`. -/
@[step_of Location.guardCutFloat]
def Location.step_cutMember (B : Mat 𝕋 n n) (X box : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  (Location.orthDefectFloat B X
    (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) B box.zonotope)).materialise

/-- A set cut by the guard, in the basis `B`. -/
@[step_of Location.guardCutFloat]
def Location.step_cutSet (B : Mat 𝕋 n n) (guard : HPolytope 𝕋 (Vec 𝕋 n))
    (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : ConZonotope 𝕋 (Vec 𝕋 n) :=
  Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := fun k => ConZonotope 𝕋 (Vec 𝕋 k)) Bᵀ
    (cZ.intersectHPolytope guard)

/-- The box in the basis `B` of a set cut by the guard. -/
@[step_of Location.guardCutFloat]
def Location.step_cutBox (m : ConZonotope.BoxMethod) (B : Mat 𝕋 n n)
    (guard : HPolytope 𝕋 (Vec 𝕋 n)) (cZ : ConZonotope 𝕋 (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  (ConZonotope.box m (Location.step_cutSet B guard cZ)).materialise

/-- The member cut by all rows of the guard, the ranges of its factors bounded in one pass; none if
certainly empty. -/
@[step_of Location.guardCutFloat]
def Location.step_cutTighten (guard : HPolytope 𝕋 (Vec 𝕋 n)) (Z : Zonotope (Vec 𝕋 n)) :
    Option (Zonotope (Vec 𝕋 n)) :=
  ((Z.conZonotope.intersectHPolytope guard).rescaleIterFloat (half^[52] one)).map fun cZ =>
    cZ.zonotope

/-- The box in the basis `B` that the member of `B` is made of, none if certainly empty; `X` is a
box of the sets. -/
@[step_of Location.guardCutFloat]
def Location.step_cutBasisBox (method : GuardMethod) (guard : HPolytope 𝕋 (Vec 𝕋 n))
    (nv : Vec 𝕋 n) (γ : 𝕋) (X : Interval (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n)))
    (B : Mat 𝕋 n n) : Option (Interval (Vec 𝕋 n)) :=
  match method with
  | .zonoGirard =>
    Location.step_cutJoin (Rs.map (ZonoBundle.boxMeet fun Z =>
      Location.zonoGirardBoxFloat B Z [] nv γ))
  | .nondet m =>                                                    -- the box of the sets, then cut
    match Location.step_cutJoin (Rs.map (ZonoBundle.boxMeet fun Z =>
        (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) Bᵀ Z).interval)) with
    | none => none
    | some box =>
      let cut := Location.step_cutClose
        (Location.step_cutBox m B guard (Location.step_cutMember B X box).conZonotope)
      if cut.representsa_emptySet then none else some cut
  | .conZonotope order m =>
    Location.step_cutJoin (Rs.map fun R => if hk : 0 < R.k then
      Location.step_cutBox m B guard ((R.reduce order).materialise.conZonotopeAll hk)
    else Interval.origin n)

/-- The sets whose boxes `step_cutBasisBox` joins for a method that keeps the constraints; none
for `zonoGirard`, which boxes no constrained zonotope. -/
@[step_of Location.guardCutFloat]
def Location.step_cutSets (method : GuardMethod) (guard : HPolytope 𝕋 (Vec 𝕋 n))
    (X : Interval (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n))) (B : Mat 𝕋 n n) :
    List (ConZonotope 𝕋 (Vec 𝕋 n)) :=
  match method with
  | .zonoGirard => []
  | .nondet _ =>
    match Location.step_cutJoin (Rs.map (ZonoBundle.boxMeet fun Z =>
        (Mtimes.mtimes (𝕄 := Mat 𝕋) (ContSet := 𝒵[𝕋]) Bᵀ Z).interval)) with
    | none => []
    | some box => [Location.step_cutSet B guard (Location.step_cutMember B X box).conZonotope]
  | .conZonotope order _ =>
    Rs.filterMap fun R => if hk : 0 < R.k then
      some (Location.step_cutSet B guard ((R.reduce order).materialise.conZonotopeAll hk))
    else none

/-- The member of the basis `B`, none if certainly empty; `X` is a box of the sets. -/
@[step_of Location.guardCutFloat]
def Location.step_cutBasis (method : GuardMethod) (guard : HPolytope 𝕋 (Vec 𝕋 n)) (nv : Vec 𝕋 n)
    (γ : 𝕋) (X : Interval (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n))) (B : Mat 𝕋 n n) :
    Option (Zonotope (Vec 𝕋 n)) :=
  match Location.step_cutBasisBox method guard nv γ X Rs B with
  | none => none
  | some box =>
    let Z := Location.step_cutMember B X box
    -- `zonoGirard` has used one equality only: the other rows of the guard cut the member again
    match method with
    | .zonoGirard =>
      if guard.m = 0 ∧ guard.me = 1 then some Z else Location.step_cutTighten guard Z
    | _ => some Z

/-- The box of all sets, for the defect of the bases. -/
@[step_of Location.guardCutFloat]
def Location.step_cutHull (R₀ : ZonoBundle (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n))) :
    Interval (Vec 𝕋 n) :=
  Interval.orList (R₀.boxMeet Zonotope.interval) (Rs.map (ZonoBundle.boxMeet Zonotope.interval))

/-- Whether the method needs a hyperplane that the guard does not have. -/
@[step_of Location.guardCutFloat]
def Location.step_cutRefused (method : GuardMethod) (guard : HPolytope 𝕋 (Vec 𝕋 n)) : Bool :=
  match method with
  | .zonoGirard => guard.firstEquality?.isNone
  | _ => false


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The part of the union of the bundles `R₀ :: Rs` in the guard, one member per basis. -/
def Location.guardCutFloat (method : GuardMethod) (Bs : List (Mat 𝕋 n n))
    (R₀ : ZonoBundle (Vec 𝕋 n)) (Rs : List (ZonoBundle (Vec 𝕋 n)))
    (guard : HPolytope 𝕋 (Vec 𝕋 n)) : Option (Option (ZonoBundle (Vec 𝕋 n))) :=
  if (R₀ :: Rs).any (fun R => R.k == 0) || Location.step_cutRefused method guard then none else
  -- 1. the hyperplane of the guard, which `zonoGirard` needs
  let (nv, γ) := guard.firstEquality?.getD (fun _ => zero, zero)
  -- 2. the box of all sets, for the defect of the bases
  let X := Location.step_cutHull R₀ Rs
  -- 3. the members
  some ((Bs.mapM (Location.step_cutBasis method guard nv γ X (R₀ :: Rs))).map ZonoBundle.ofList)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

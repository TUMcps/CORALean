module

public import CORALean.ContSet.Zonotope.Float.Operations.AllPieces
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.GuardRegion
public import CORALean.HybridDynamics.Operations.LevelSetTightenDomain
public import CORALean.Specification.Instances

@[expose] public section

/-!
# `GuardRegion.missFloat`: a polynomial zonotope certainly outside of a region

The set is enclosed by its zonotope. A polytope is missed if one row is certified violated over it.
A level set is missed if one constraint is: over the box of the zonotope the function's range lies
above zero, below zero for an equality, or the box is contracted to nothing by the equality
(`tightenDomainFloat`). A function whose domain the box may leave certifies nothing. Where the box
decides nothing, the zonotope is halved along its longest generator up to `split` times and every
piece has to be missed (`Zonotope.allPieces`).

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `split` – largest number of halvings of the zonotope
* `G` – region
* `S` – polynomial zonotope

## Output
* whether the set is certainly outside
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

/-- Whether no state of the box satisfies the constraint. -/
@[step_of GuardRegion.missFloat]
def GuardRegion.step_missed (p k roots : ℕ) (B : Interval (Vec 𝕋 n)) (c : DynExpr 𝕋 × Bool) :
    Bool :=
  let U : Interval (Vec 𝕋 0) := Interval.point Fin.elim0
  let r := (c.1.encloseFloat p B U).materialise
  (c.1.isRegularCheck p B U &&
    (ltStrict zero (r.inf 0) || (c.2 && ltStrict (r.sup 0) zero))) ||
    (c.2 && (Float.LevelSet.tightenDomainFloat p k roots [c.1] B).isNone)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the polynomial zonotope is certainly outside of the region. -/
def GuardRegion.missFloat (p k roots split : ℕ) (G : GuardRegion 𝕋 n) (S : PolyZonotope (Vec 𝕋 n)) :
    Bool :=
  let Z := S.zonotopeFold.materialise
  match G with
  | .polytope P => IsDisjoint.isDisjoint P Z
  | .level cs => Z.allPieces (fun B => cs.any (GuardRegion.step_missed p k roots B)) split

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

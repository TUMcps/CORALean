module

public import CORALean.ContSet.Zonotope.Float.Operations.AllPieces
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSame
public import CORALean.ContDynamics.NonlinearSys.Operations.FlowUpFloat
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.HPolytope.Float.Operations.Basic
public import CORALean.ContSet.HPolytope.Float.Operations.EqVec
public import CORALean.ContSet.Zonotope.Float.Operations.Materialise
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.GuardRegion
public import CORALean.HybridDynamics.Operations.LevelSetTightenDomain

@[expose] public section

/-!
# `GuardRegion.inwardFloat`: a set the flow does not carry through a guard

CORA's `checkFlow` for a nonlinear flow, repaired. A function `h` that is certified at most zero on
the invariant and at least zero on the guard orients the guard: a row of the invariant's polytope
that is the opposite of one of the guard's, or a constraint of the invariant's level set that is one
of the guard's. CORA.cpp orients it by the center of the first reach set instead, which can turn it
the wrong way (`checkFlowCora_drops_jump_counterexample`). On the box of the set, contracted to
`h = 0`, the growth of `h` along the flow must be certified below zero (`flowUpFloat`); CORA.cpp
drops at zero as well. Where the box decides nothing, up to `split` halvings of the zonotope do.

## Inputs
* `p` – tuning of the elementary functions
* `k` – Newton steps of `pi`
* `roots` – bisections of a root
* `split` – largest number of halvings of the zonotope
* `inv` – invariant
* `f` – trees of the flow
* `U` – input set
* `G` – guard
* `S` – reach set

## Output
* whether no stay of positive length can leave the set through the guard
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float CORALean.Float.FloatOps

variable {n m : ℕ} {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The halfspaces `c·x ≤ d` of the rows of a polytope, an equality as two. -/
@[step_of GuardRegion.inwardFloat]
def GuardRegion.step_halfspaces (P : HPolytope 𝕋 (Vec 𝕋 n)) : List (Vec 𝕋 n × 𝕋) :=
  (List.finRange P.m).map (fun i => (P.A i, P.bU i)) ++
    (List.finRange P.me).flatMap fun i => [(P.Ae i, P.beU i), (-P.Ae i, P.beLN i)]

/-- The tree of `c·x - d`, zero coefficients left out. -/
@[step_of GuardRegion.inwardFloat]
def GuardRegion.step_rowTree (c : Vec 𝕋 n) (d : 𝕋) : DynExpr 𝕋 :=
  .sub ((List.finRange n).foldl (fun t j => if HPolytope.eqScalar (c j) zero then t
    else .add t (.mul (.const (c j)) (.x j))) .zero) (.const d)

/-- The functions a constraint bounds by zero, both signs of an equality. -/
@[step_of GuardRegion.inwardFloat]
def GuardRegion.step_signed (c : DynExpr 𝕋 × Bool) : List (DynExpr 𝕋) :=
  if c.2 then [c.1, .neg c.1] else [c.1]

/-- Functions at most zero on `inv` and at least zero on `G`. -/
@[step_of GuardRegion.inwardFloat]
def GuardRegion.step_outward (inv G : GuardRegion 𝕋 n) : List (DynExpr 𝕋) :=
  match inv, G with
  | .polytope P, .polytope Q =>
    ((GuardRegion.step_halfspaces P).filter fun r => (GuardRegion.step_halfspaces Q).any fun s =>
      HPolytope.eqVec s.1 (-r.1) && le s.2 (-r.2)).map fun r => GuardRegion.step_rowTree r.1 r.2
  | .level cs, .level ds =>
    (cs.flatMap GuardRegion.step_signed).filter fun h =>
      (ds.flatMap GuardRegion.step_signed).any fun g => g.same (.neg h) || h.same (.neg g)
  | _, _ => []


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the flow certainly points into the invariant wherever the set meets the guard. -/
def GuardRegion.inwardFloat (p k roots split : ℕ) (inv : GuardRegion 𝕋 n) (f : Fin n → DynExpr 𝕋)
    (U : Zonotope (Vec 𝕋 m)) (G : GuardRegion 𝕋 n) (S : PolyZonotope (Vec 𝕋 n)) : Bool :=
  let hs := GuardRegion.step_outward inv G
  S.zonotopeFold.materialise.allPieces (fun B => hs.any fun h =>
    -- the states of the box on the guard
    match Float.LevelSet.tightenDomainFloat p k roots [h] B with
    | none => true
    | some B =>
      match NonlinearSys.flowUpFloat p f h B U.interval with
      | none => false
      | some v => ltStrict v zero) split

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

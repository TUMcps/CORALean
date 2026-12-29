module

public import CORALean.Global.StepOf
public import CORALean.Global.LinProg.LinprogFloat
public import CORALean.Global.LinProg.ExactOfHost
public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.MemberCertified

@[expose] public section

/-!
# A point in a constrained zonotope: CORA.cpp's checked verdict

CORA.cpp's `ConZonotope::contains` of a point while its programs are checked, at a tolerance that is
only rounding: the solver proposes factors in the unit box with `A x = b` and `G x = p - c`, the
answer is what they prove (`ExactConZonotope.memberCertified`). A coordinate may miss the set by
`tol`, or by that share of its size if more, at most the default tolerance of CORA.cpp, a hundred
units in the last place.

## Inputs
* `tol` – tolerance
* `Z` – the set
* `p` – the point

## Output
* whether the point is proved in the set, up to the tolerance; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- How far a coordinate `v` may lie from the set: `outside_reach` in exact arithmetic. -/
@[step_of HostConZonotope.containsCertified]
def HostConZonotope.step_reach (tol v : ℚ) : ℚ := max tol (min tol (100 / 2 ^ 52) * |v|)

/-- Factors of the point `p` as the solver finds them; a set without factors has the empty ones. -/
@[step_of HostConZonotope.containsCertified]
def HostConZonotope.step_pointHint (Z : HostConZonotope 𝕋) (p : Array 𝕋) : Option (Array ℚ) :=
  if Z.m = 0 then some #[] else
  let d := (List.range Z.n).toArray.map fun i => subUp (p.getD i zero) (Z.c.getD i zero)
  match linprogFloat (LinProg.boxProgram Z.m (Z.A ++ Z.G) (Z.b ++ d)) [#[]] with
  | .ok [r] => if r.status = .optimal then some (r.x.map ToRat.toRat) else none
  | _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

def HostConZonotope.containsCertified (tol : 𝕋) (Z : HostConZonotope 𝕋) (p : Array 𝕋) : Bool :=
  let q := (List.range Z.n).toArray.map fun i => ToRat.toRat (p.getD i zero)
  (Z.step_pointHint p).any fun x =>
    Z.exact.memberCertified (q.map (step_reach (ToRat.toRat tol))) q x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

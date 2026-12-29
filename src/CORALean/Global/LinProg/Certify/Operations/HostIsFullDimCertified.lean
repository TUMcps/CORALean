module

public import CORALean.Global.StepOf
public import CORALean.Global.LinProg.LinprogFloat
public import CORALean.Global.LinProg.ExactOfHost
public import CORALean.Global.LinProg.Certify.Operations.Basic
public import CORALean.Global.LinProg.Certify.Operations.InteriorCertified

@[expose] public section

/-!
# Full dimension of constrained zonotopes and bundles: CORA.cpp's checked verdict

CORA.cpp's `ConZonotope::is_full_dim` and `ZonoBundle::is_full_dim` while its programs are checked:
the solver proposes factors about the middle, the answer is what they prove
(`ExactConZonotope.interiorCertified`). CORA takes the rank of `G null(A)`, which says nothing of a
set whose factors the constraints pin on the unit box.

## Inputs
* `tol` – the thickness that is refused
* `S` – the set as rational data, `Z.exact` or the `exactBundle` of the members
* `Z` – the set as the solver sees it, with the factors of `S`

## Output
* whether an interior point of `S` is proved; `false` proves nothing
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

/-- Factors about the middle: the mean of the points that minimize and maximize every factor. -/
@[step_of HostConZonotope.isFullDimCertified]
def HostConZonotope.step_middleHint (Z : HostConZonotope 𝕋) : Option (Array ℚ) :=
  if Z.m = 0 then some #[] else
  -- the ends of every factor
  let costs := (List.range Z.m).flatMap fun j =>
    [(Array.replicate Z.m zero).set! j one, (Array.replicate Z.m zero).set! j (neg one)]
  match linprogFloat (LinProg.boxProgram Z.m Z.A Z.b) costs with
  | .ok rs =>
    if rs.all fun r => r.status = .optimal then
      -- their mean
      some ((List.range Z.m).toArray.map fun j =>
        (rs.map fun r => ToRat.toRat (r.x.getD j zero)).sum / (2 * Z.m))
    else none
  | .error _ => none


-- =====================================  MAIN DEFINITION  ====================================== --

def HostConZonotope.isFullDimCertified (tol : 𝕋) (S : ExactConZonotope) (Z : HostConZonotope 𝕋) :
    Bool :=
  Z.step_middleHint.any fun x => S.interiorCertified (ToRat.toRat tol) x

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

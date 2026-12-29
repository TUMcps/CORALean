module

public import CORALean.Global.LinProg.Certify.Operations.MemberCertified
public import CORALean.Global.LinProg.Certify.Definitions.Basic
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Points of a constrained zonotope, each proved by exact factors

CORA.cpp's points of a constrained zonotope and of a zonotope bundle (its center, its vertices, its
random points) while its programs are checked: they are the solver's, and are only given if factors
of the set prove every one of them near the set (`ExactConZonotope.memberCertified`), in each
coordinate up to `tol`, or that share of the coordinate if it is larger than one.

## Inputs
* `S` – the set
* `tol` – the tolerance
* `P` – the points
* `X` – the solver's factors, a row per point

## Output
* the points, none if one of them is not proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ExactConZonotope.pointsCertified (S : ExactConZonotope) (tol : 𝕋) (P X : Array (Array 𝕋)) :
    Option (Array (Array 𝕋)) :=
  let t := ToRat.toRat tol
  if (List.range P.size).all fun k =>
      let p := (List.range S.n).toArray.map fun i => ToRat.toRat ((P.getD k #[]).getD i zero)
      S.memberCertified (p.map fun v => t * max 1 |v|) p ((X.getD k #[]).map ToRat.toRat)
  then some P else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

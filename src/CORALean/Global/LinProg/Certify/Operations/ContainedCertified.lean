module

public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Operations.RowFollows
public import CORALean.Global.LinProg.HalfspaceCompact

@[expose] public section

/-!
# One polytope in another, by its rows, proved

CORA.cpp's containment of halfspace polytopes: every row of the outer one follows from the rows of
the inner one, by a certificate (`LinProg.rowFollows`). At a positive tolerance both are compared by
their unit rows, and a row that the inner one has up to the tolerance needs no program: the bound of
a rounded normal over an unbounded set would be infinite. Without one, `true` proves the inclusion.

## Inputs
* `tol` – tolerance, none unless positive
* `S` – the rows of the outer polytope
* `P` – the rows of the inner polytope

## Output
* whether `P` is proved to lie in `S`, up to `tol`; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The rows that are compared: of length one at a positive tolerance, else as they are. -/
@[step_of containedCertified]
def step_compared (tol : 𝕋) (H : HalfspaceRows 𝕋) : Option (HalfspaceRows 𝕋) :=
  if ltStrict zero tol then H.normalizeRowsFloat else some H

/-- Whether `H` has the row `aᵀx ≤ b` up to a positive tolerance, entry by entry. -/
@[step_of containedCertified]
def step_hasRow (tol : 𝕋) (H : HalfspaceRows 𝕋) (a : Array 𝕋) (b : 𝕋) : Bool :=
  let R := H.equalityToInequalityFloat
  ltStrict zero tol && (List.range R.1.size).any fun k =>
    ((List.range H.n).all fun j =>
      withinTolMul tol ((R.1.getD k #[]).getD j zero) (a.getD j zero)) &&
      withinTolMul tol (R.2.getD k zero) b


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every row of `S`, its equalities as two, is one of `P` or follows from `P`. -/
def containedCertified [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (tol : 𝕋) (S P : HalfspaceRows 𝕋) :
    Bool :=
  match step_compared tol S, step_compared tol P with
  | some S, some P =>
    let R := S.equalityToInequalityFloat
    (0 < P.n ∧ S.n = P.n : Bool) && (List.range R.1.size).all fun i =>
      let (a, b) := (R.1.getD i #[], R.2.getD i zero)
      step_hasRow tol P a b || (ofHalfspaces P #[] #[]).rowFollows tol a b
  | _, _ => false

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

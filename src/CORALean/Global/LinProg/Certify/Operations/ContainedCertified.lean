module

public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces
public import CORALean.Global.LinProg.Certify.Operations.RowFollows
public import CORALean.Global.LinProg.HalfspaceCompact

@[expose] public section

/-!
# One polytope in another, by its rows, proved

CORA.cpp's containment of halfspace polytopes: every row of the outer one follows from the rows of
the inner one, by a certificate (`LinProg.rowFollows`). At a positive tolerance a row that the inner
one has up to the tolerance needs no program: the bound of a rounded normal over an unbounded set
would be infinite. Rows are compared over the rationals, each in the units of its largest
coefficient.

## Inputs
* `tol` – tolerance, none unless positive
* `S` – the rows of the outer polytope
* `P` – the rows of the inner polytope

## Output
* whether `P` is proved to lie in `S`, up to `tol`; `false` proves nothing
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   29-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- Whether `H` has the row `aᵀx ≤ b` up to a positive tolerance, entry by entry: both rows with
their largest coefficients scaled to one, the offsets also relative to the smaller magnitude. -/
@[step_of containedCertified]
def step_hasRow (tol : 𝕋) (H : HalfspaceRows 𝕋) (a : Array 𝕋) (b : 𝕋) : Bool :=
  let R := H.equalityToInequalityFloat
  let t := ToRat.toRat tol
  let (m, q) := (rowSize H.n a, ToRat.toRat b)
  ltStrict zero tol && (0 < m : Bool) && (List.range R.1.size).any fun k =>
    let (a', q') := (R.1.getD k #[], ToRat.toRat (R.2.getD k zero))
    let m' := rowSize H.n a'
    (0 < m' ∧ |q * m' - q' * m| ≤ t * max (m * m') (min (|q| * m') (|q'| * m)) : Bool) &&
      (List.range H.n).all fun j => decide (|ToRat.toRat (a.getD j zero) * m' -
        ToRat.toRat (a'.getD j zero) * m| ≤ t * (m * m'))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every row of `S`, its equalities as two, is one of `P` or follows from `P`. -/
def containedCertified (tol : 𝕋) (S P : HalfspaceRows 𝕋) : Bool :=
  let R := S.equalityToInequalityFloat
  (0 < P.n ∧ S.n = P.n : Bool) && (List.range R.1.size).all fun i =>
    let (a, b) := (R.1.getD i #[], R.2.getD i zero)
    step_hasRow tol P a b || (ofHalfspaces P #[] #[]).rowFollows tol a b

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

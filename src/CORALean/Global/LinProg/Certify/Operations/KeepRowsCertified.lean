module

public import CORALean.Global.LinProg.Certify.Operations.Certify
public import CORALean.Global.LinProg.Certify.Operations.OfHalfspaces

@[expose] public section

/-!
# Dropping only what is redundant: the rows of a polytope left out, proved to follow from the others

CORA.cpp's `priv_compact` leaves out the inequality rows that its programs, compared with a
tolerance, find redundant. A row that is needed and dropped enlarges the set, which is no harm in an
enclosure but is in a safe set. Here the caller proposes the rows to keep; for every other row the
largest value over the kept ones is bounded with a certificate (`LinProg.certify`), and the bound
must not exceed the offset, without a tolerance. The kept rows are unchanged.

## Inputs
* `H` – the rows of the polytope
* `keep` – positions of the inequality rows to keep

## Output
* the polytope of the kept rows, or none where a row is not proved redundant
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]

namespace LinProg


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The polytope of the rows at the positions `keep`, all equalities kept. -/
@[step_of keepRowsCertified]
def step_keptRows (H : HalfspaceRows 𝕋) (keep : List ℕ) : HalfspaceRows 𝕋 :=
  { H with
    A := keep.toArray.map fun i => H.A.getD i #[]
    b := keep.toArray.map fun i => H.b.getD i zero }

/-- Whether the certificate of the cost `-aᵢ` bounds `aᵢᵀx` by `bᵢ`, or proves the set empty. -/
@[step_of keepRowsCertified]
def step_follows (H : HalfspaceRows 𝕋) (i : ℕ) (q : LinProgCertificate 𝕋) : Bool :=
  q.empty || q.lower.any fun v => le (neg v) (H.b.getD i zero)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The kept rows of `H`, if every other inequality row is proved to follow from them. -/
def keepRowsCertified (H : HalfspaceRows 𝕋) (keep : List ℕ) : Option (HalfspaceRows 𝕋) :=
  let K := step_keptRows H keep
  -- the rows left out, each a program over the kept ones
  let dropped := (List.range H.b.size).filter fun i => !keep.contains i
  let costs := dropped.map fun i => (List.range H.n).toArray.map fun j =>
    neg ((H.A.getD i #[]).getD j zero)
  match (ofHalfspaces K #[] #[]).certify costs with
  | .error _ => none
  | .ok qs =>
    if 0 < H.n ∧ (keep.all fun i => decide (i < H.b.size)) = true ∧
        ((dropped.zip qs).all fun p => step_follows H p.1 p.2.2) = true then some K
    else none

end LinProg

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyHullProgramFloat
public import CORALean.Global.Float.Sqrt
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed

@[expose] public section

/-!
# `LinearSys.verifyHullLengthFloat`, CORA's `aux_distanceIntersectionZono`

The programs' values as CORA.cpp's solver returns them: a suggestion, which chooses the next
error bound. `IndexedProgram.certify` bounds the same values with a proof.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `P` – halfspaces of a specification

## Output
* the length, none where the solver finds no point; an error it raises
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Twice the 2-norm of the radius of the interval hull of the zonotope's points in the polytope. -/
def LinearSys.verifyHullLengthFloat (Z : LinearSys.VerifyZono 𝕋 q)
    (P : LinearSys.VerifyPolytope 𝕋 q) : Except String (Option 𝕋) := do
  -- the least and the largest value of every coordinate
  let mut sum : 𝕋 := zero
  for d in List.finRange q do
    let lo ← (LinearSys.verifyHullProgramFloat Z P d one).solve
    let hi ← (LinearSys.verifyHullProgramFloat Z P d (neg one)).solve
    if lo.status ≠ .optimal || hi.status ≠ .optimal then return none
    let w := subUp (subUp (Z.c d) hi.fval) (addUp (Z.c d) lo.fval)
    sum := addUp sum (mulUp (mulUp (half (half one)) w) w)
  pure (some (mulUp (addUp one one) (sqrtUp 60 sum)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

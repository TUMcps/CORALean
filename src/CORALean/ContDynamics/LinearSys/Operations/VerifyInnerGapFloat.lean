module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyGapProgramFloat
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed

@[expose] public section

/-!
# `LinearSys.verifyInnerGapFloat`, CORA's `aux_intersectionCheckInner`

The program's value as CORA.cpp's solver returns it: a suggestion, which chooses the next error
bound and where a witness is sought. `IndexedProgram.certify` bounds the same value with a proof.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `ρ` – float radius of the ball of the inner approximation
* `P` – halfspaces of a specification

## Output
* the distance, none where the solver finds no point; an error it raises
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

/-- The 1-norm distance of the inner approximation and the polytope. -/
def LinearSys.verifyInnerGapFloat (Z : LinearSys.VerifyZono 𝕋 q) (ρ : 𝕋)
    (P : LinearSys.VerifyPolytope 𝕋 q) : Except String (Option 𝕋) := do
  let r ← (LinearSys.verifyGapProgramFloat Z ρ P).solve
  pure (if r.status = .optimal then some r.fval else none)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

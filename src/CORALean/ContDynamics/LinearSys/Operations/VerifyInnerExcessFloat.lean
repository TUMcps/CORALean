module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyPolytope
public import CORALean.ContDynamics.LinearSys.Operations.VerifyReachProgramFloat
public import CORALean.Global.LinProg.Certify.Operations.SolveIndexed

@[expose] public section

/-!
# `LinearSys.verifyInnerExcessFloat`, CORA's `aux_containmentCheckInner`

The program's value as CORA.cpp's solver returns it: a suggestion, which chooses the next error
bound and where a witness is sought. `IndexedProgram.certify` bounds the same value with a proof.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `ρ` – float radius of the ball of the inner approximation
* `P` – halfspaces of a specification

## Output
* the largest excess over a halfspace, none where the solver finds no point; an error it raises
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

/-- How far the inner approximation reaches out of the halfspaces: the largest `a'z - b`. -/
def LinearSys.verifyInnerExcessFloat (Z : LinearSys.VerifyZono 𝕋 q) (ρ : 𝕋)
    (P : LinearSys.VerifyPolytope 𝕋 q) : Except String (Option 𝕋) :=
  P.rows.foldlM (fun d ab => do
    let some d := d | pure none
    let r ← (LinearSys.verifyReachProgramFloat Z ρ ab.1).solve
    if r.status ≠ .optimal then return none
    let c₀ : Vec 𝕋 q := fun i => subUp (Z.c i) (LinearSys.verifyBallVertex ρ 0 i)
    pure (some (maximum d (subUp (subUp (LinearSys.verifyDotFloat ab.1 c₀) ab.2) r.fval))))
    (some (neg (divUp one zero)))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

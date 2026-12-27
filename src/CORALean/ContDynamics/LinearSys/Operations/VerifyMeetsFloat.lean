module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyInnerGapFloat
public import CORALean.Global.Float.RatUp

@[expose] public section

/-!
# `LinearSys.verifyMeetsFloat`, CORA's `aux_intersectionCheckFast`

The rows first, then the linear program as CORA.cpp's solver returns it: a suggestion, which chooses
whether a step counts for the next error bound.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `P` – halfspaces of a specification

## Output
* whether the two sets meet; an error the solver raises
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

/-- Whether the zonotope meets the polytope: no halfspace separates them, and their distance is at
most `1e-9`, the solver's accuracy. -/
def LinearSys.verifyMeetsFloat (Z : LinearSys.VerifyZono 𝕋 q) (P : LinearSys.VerifyPolytope 𝕋 q) :
    Except String Bool := do
  let gs := Z.generators
  if P.rows.any fun ab => ltStrict zero (subUp (subUp (LinearSys.verifyDotFloat ab.1 Z.c)
      (LinearSys.verifyWidthFloat ab.1 gs)) ab.2) then return false
  match ← LinearSys.verifyInnerGapFloat Z zero P with
  | some d => pure (le d (ratUp (4835703278458517 / 2 ^ 82)))
  | none => pure false

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

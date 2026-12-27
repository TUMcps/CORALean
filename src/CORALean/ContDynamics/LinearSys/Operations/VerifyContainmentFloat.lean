module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyPolytope
public import CORALean.ContDynamics.LinearSys.Operations.Basic

@[expose] public section

/-!
# `LinearSys.verifyContainmentFloat`, how far an output set reaches out of a safe set

CORA's `aux_containmentCheckZono`: the largest `a'c + Σⱼ |a'gⱼ| - b` over the halfspaces, at most 0
exactly when the zonotope is contained. The generators are those of the set, then its box where that
has a width; the magnitude of `a'gⱼ` covers the product rounded either way.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `P` – halfspaces of a safe set

## Output
* the largest excess over a halfspace; `-1/0` without one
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

/-- `max_i (-bᵢ + aᵢ'c + Σⱼ |aᵢ'gⱼ|)`. -/
def LinearSys.verifyContainmentFloat (Z : LinearSys.VerifyZono 𝕋 q)
    (P : LinearSys.VerifyPolytope 𝕋 q) : 𝕋 :=
  let gs := Z.generators
  P.rows.foldl (fun d ab =>
    maximum d (addUp (addUp (neg ab.2) (LinearSys.verifyDotFloat ab.1 Z.c))
      (LinearSys.verifyWidthFloat ab.1 gs)))
    (neg (divUp one zero))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

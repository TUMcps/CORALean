module

public import CORALean.ContDynamics.LinearSys.Operations.Basic

@[expose] public section

/-!
# `LinearSys.verifyTieRowsFloat`, one point for every copy of the factors

The inner approximation of radius `ρ` of an output set `Z = c + ⟨0, G⟩` is `Z` eroded by the 1-norm
ball, the points `z` with `z + v ∈ Z` for every vertex `v` of the ball: one copy of the factors per
vertex, tied by equality rows to the same point `z = c - v₀ + G β₀`
(`LinearSys.mem_verifyInnerSet_iff`). The rows stand in CORA.cpp's order.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `ρ` – float radius of the ball of the inner approximation

## Output
* the equality rows over the factors of all copies, with their right-hand sides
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

/-- The equality rows that tie copy `k ≥ 1` of the factors to copy 0, coordinate by coordinate:
`G β_k - G β₀ = v_k - v₀`. -/
def LinearSys.verifyTieRowsFloat (Z : LinearSys.VerifyZono 𝕋 q) (ρ : 𝕋) :
    List ((Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length → 𝕋) × 𝕋) :=
  let gs := Z.generators.toArray
  (List.range' 1 (LinearSys.verifyBallCopies q ρ - 1)).flatMap fun k =>
    (List.finRange q).map fun r =>
      (fun i => if i.1.1 = k then gs[i.2] r else if i.1.1 = 0 then neg (gs[i.2] r) else zero,
        subUp (LinearSys.verifyBallVertex ρ k r) (LinearSys.verifyBallVertex ρ 0 r))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

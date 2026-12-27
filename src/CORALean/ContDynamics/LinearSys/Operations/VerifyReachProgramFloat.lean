module

public import CORALean.ContDynamics.LinearSys.Operations.VerifyTieRowsFloat
public import CORALean.Global.LinProg.Certify.Definitions.IndexedProgram
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# `LinearSys.verifyReachProgramFloat`, how far the inner approximation reaches along a normal

The rows and variables stand in CORA.cpp's order. What the program means over ℝ is
`LinearSys.verifyReachProgramFloat_meaning`.

## Inputs
* `Z` – float zonotope with a box, the output set of a step
* `ρ` – float radius of the ball of the inner approximation
* `a` – float normal

## Output
* the program over the factors of all copies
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

/-- `min -a'G β₀` over the inner approximation: its value is `a'(c - v₀) - max a'z`. -/
def LinearSys.verifyReachProgramFloat (Z : LinearSys.VerifyZono 𝕋 q) (ρ : 𝕋) (a : Vec 𝕋 q) :
    IndexedProgram 𝕋 (Fin (LinearSys.verifyBallCopies q ρ) × Fin Z.generators.length) :=
  let gs := Z.generators.toArray
  { n := _, order := finProdFinEquiv.symm,
    cost := fun i => if i.1.1 = 0 then neg (LinearSys.verifyDotFloat a gs[i.2]) else zero,
    ineq := [], eq := LinearSys.verifyTieRowsFloat Z ρ,
    lower := fun _ => some (neg one), upper := fun _ => some one }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

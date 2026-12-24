module

public import CORALean.ContDynamics.LinearSys.Definitions.StepSolutionNear
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut

@[expose] public section

/-!
# The affine solution of one step in CORA.cpp's order

`H + P` at the end of the step and `enclose(X, H + P) + (F X + G u)` over it, from the homogeneous
solution `H` and the solution `P` of the constant input.

## Inputs
* `X` – start set
* `H` – homogeneous solution
* `P` – solution of the constant input

## Output
* solution with both curvatures added
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The affine solution from its two parts. -/
def LinearSys.affineSolutionNear (X : Zonotope (Vec 𝕋 n)) (H P : LinearSys.StepSolutionNear 𝕋 n) :
    LinearSys.StepSolutionNear 𝕋 n :=
  let Htp := Plus.plus H.timePoint P.timePoint
  let C := Plus.plus H.curvature P.curvature
  ⟨Htp, Plus.plus (Zonotope.encloseCut X Htp) C, C⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

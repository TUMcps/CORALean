module

public import CORALean.ContDynamics.LinearSys.Definitions.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.Definitions.StepSolutionNear
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesNear

@[expose] public section

/-!
# The homogeneous solution of one step in CORA.cpp's order

`e X` at the end of the step, `enclose(X, e X) + F X` over it. The matrix `e` is the exponential
the caller computed; its distance from the certified enclosure joins the error box.

## Inputs
* `e` – stored exponential of the step
* `M` – matrices of the step
* `X` – start set

## Output
* solution with its curvature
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

/-- `e X`, `enclose(X, e X) + F X` and `F X`. -/
def LinearSys.homogeneousSolutionNear (e : Mat 𝕋 n n) (M : LinearSys.StepMatricesNear 𝕋 n)
    (X : Zonotope (Vec 𝕋 n)) : LinearSys.StepSolutionNear 𝕋 n :=
  let Htp := Zonotope.mtimesNear e M.E X
  let C := Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) M.F X
  ⟨Htp, Plus.plus (Zonotope.encloseCut X Htp) C, C⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

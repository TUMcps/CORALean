module

public import CORALean.ContDynamics.LinearSys.Definitions.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.Definitions.StepSolutionNear
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputRemainderEntrywiseFloat
public import CORALean.ContDynamics.LinearSys.Operations.IntegralSumNear
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut
public import CORALean.ContSet.Zonotope.Float.Operations.IsOriginStored
public import CORALean.ContSet.Zonotope.Float.Operations.MtimesNear
public import CORALean.ContSet.Zonotope.Float.Operations.Point

@[expose] public section

/-!
# The solution of a constant input in CORA.cpp's order

At the end of the step `Φ U` for a stored matrix `Φ` of the integral, CORA.cpp's `A⁻¹ (e^{AΔt} -
I)`, or the sum of the series applied to `U` plus the remainder; over the step the hull with the
origin plus the curvature `G U`. The distance of the exact integral from the stored matrix joins
the error box.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `Φ` – stored matrix of the integral, if any
* `M` – matrices of the step
* `U` – set of constant inputs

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

/-- `Φ U` or the series, its hull with the origin plus `G U`, and `G U`. -/
def LinearSys.particularConstantNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ)
    (Φ : Option (Mat 𝕋 n n)) (M : LinearSys.StepMatricesNear 𝕋 n) (U : Zonotope (Vec 𝕋 n)) :
    LinearSys.StepSolutionNear 𝕋 n :=
  let origin : Zonotope (Vec 𝕋 n) := Zonotope.point fun _ => zero
  if U.isOriginStored then ⟨origin, origin, origin⟩ else
  let S := sys.integralSumNear Δt M.T η
  let R := MatExp.intervalInputRemainderEntrywise Δt M.W
  let Ptp := match Φ with
    | some Φ => Zonotope.mtimesNear Φ (Interval.matPlus S.2 R).materialiseMat U
    | none => Plus.plus (Zonotope.mtimesNear S.1 S.2 U)
        (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) R U)
  let C := Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) M.G U
  ⟨Ptp, Plus.plus (Zonotope.encloseCut Ptp origin) C, C⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.Definitions.StepMatricesNear
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.IntervalInputRemainderEntrywiseFloat
public import CORALean.ContDynamics.LinearSys.Operations.IntegralSumNear
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Interval.Float.Operations.MtimesIntervalMat
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContSet.Zonotope.Float.Operations.OfError

@[expose] public section

/-!
# The solution of a constant input by one interval matrix

`[J - Δt W, J + Δt W] p` with the stored sum `J` of the integral terms, as `initReach` of CORA.cpp
maps the point `B u`; the distance of the exact sum from `J` joins the error box.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `M` – matrices of the step
* `p` – constant input

## Output
* zonotope of the constant solution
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

/-- The constant input mapped by the integral with its remainder. -/
def LinearSys.constantByMatrixNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ)
    (M : LinearSys.StepMatricesNear 𝕋 n) (p : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let S := sys.integralSumNear Δt M.T η
  let D : Interval (Mat 𝕋 n n) := ⟨fun i j => subDown (S.2.inf i j) (S.1 i j),
    fun i j => subUp (S.2.sup i j) (S.1 i j)⟩
  let J : Interval (Mat 𝕋 n n) := ⟨fun i j => addDown (S.1 i j) (neg (mulUp Δt (M.W i j))),
    fun i j => addUp (S.1 i j) (mulUp Δt (M.W i j))⟩
  Plus.plus (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) J.materialiseMat p)
    (Zonotope.ofError (Interval.mtimesIntervalMat D.materialiseMat p.interval))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

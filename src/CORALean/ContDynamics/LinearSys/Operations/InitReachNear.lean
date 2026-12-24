module

public import CORALean.ContDynamics.LinearSys.Definitions.ReachStepNear
public import CORALean.ContDynamics.LinearSys.Operations.ConstantByMatrixNear
public import CORALean.ContDynamics.LinearSys.Operations.ParticularTimeVaryingNear
public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_ZonotopeWithError
public import CORALean.ContSet.Zonotope.Float.Operations.EncloseCut
public import CORALean.ContSet.Zonotope.Float.Operations.IsOriginStored
public import CORALean.ContSet.Zonotope.Float.Operations.Point
public import CORALean.ContSet.Zonotope.Float.Operations.WithoutError

@[expose] public section

/-!
# The first step of the reachable set in CORA.cpp's order

`initReach` of CORA.cpp for `standard` and `wrapping_free`: the reduced input solution, the
constant input by one interval matrix, the end `e X + trans`, the enclosure plus `F X` and `G p`,
both reduced to the order `ρ`; the wrapping-free algorithm keeps the input solutions as a box.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `M` – matrices of the step
* `X` – start set
* `V` – time-varying input
* `p` – constant input, if any

## Output
* sets of the step and the state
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

/-- The sets of the first step and the state. -/
def LinearSys.initReachNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ) (e : Mat 𝕋 n n) (ρ : ℕ)
    (wf : Bool) (M : LinearSys.StepMatricesNear 𝕋 n) (X : Zonotope (Vec 𝕋 n))
    (V : Zonotope (Vec 𝕋 n)) (p : Option (Zonotope (Vec 𝕋 n))) : LinearSys.ReachStepNear 𝕋 n :=
  let origin : Zonotope (Vec 𝕋 n) := Zonotope.point fun _ => zero
  let RV := if V.isOriginStored then origin else
    Reduce.reduce (sys.particularTimeVaryingNear Δt η M V) ρ
  let trans := match p with
    | none => origin
    | some p => sys.constantByMatrixNear Δt η M p
  let Htp := Plus.plus (Zonotope.mtimesNear e M.E X) trans
  let H := Plus.plus (Zonotope.encloseCut X Htp)
    (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) M.F X)
  let H' := match p with
    | none => H
    | some p => Plus.plus H (Mtimes.mtimes (𝕄 := ℐ[𝕋]) (ContSet := 𝒵[𝕋]) M.G p)
  let hom := Reduce.reduce H' ρ
  let homTp := Reduce.reduce Htp ρ
  let par := if wf then Interval.zonotopeWithError (Zonotope.withoutError RV).interval RV.I_error
      else RV
  ⟨Plus.plus hom RV, Plus.plus homTp RV, ⟨hom, homTp, RV, par, trans⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

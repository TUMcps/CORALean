module

public import CORALean.ContDynamics.LinParamSys.LinParamSys
public import CORALean.ContSet.Zonotope.Float.Instances
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.AdmissibleOrderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.NormUpperBoundFloat
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Operations.MatSmul

@[expose] public section

/-!
# The Taylor order of a step at a float matrix zonotope

The first order from `max η 2` at which both remainder bounds of a step are admissible: that of the
exponential, at the box of `Δt A`, and that of the correction and the input solution, at `Δt` times
the box of `A` (`LinParamSys.reachZonoOrderFloat_spec`).

## Inputs
* `sys` – system
* `Δt` – step size
* `η` – requested Taylor order

## Output
* the order, or none up to 4096 more
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinParamSys.reachZonoOrderFloat (sys : LinParamSys 𝕄𝒵[𝕋] n) (Δt : 𝕋) (η : ℕ) : Option ℕ :=
  let a := MatExp.normUpperBound (Zonotope.matSmul Δt Δt sys.A).matInterval
  let b := MatExp.normUpperBound (Interval.smul Δt Δt sys.A.matInterval)
  MatExp.admissibleOrder (maximum a b) (max η 2) 4096

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

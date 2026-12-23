module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoVaryingFloat
public import CORALean.Specification.Instances

@[expose] public section

/-!
# `LinParamSys.reachZonoUnboundedFloat`: varying parameters, for all times

Two runs of `reachZonoVaryingFloat` that together hold every later state. The first goes from the
initial set over the horizon, `k₀` steps. The second goes from a box `I` that holds the initial set,
over `K` steps more. If its set after `K` steps lies in `I`, then so does the state after every
multiple of `K` steps, and every state after the horizon is in one of the last `K` windows of the
second run: its first `k₀` ones, where the box still shrinks, are not needed. The box is an input;
one that does not work gives no answer. A search in projections, as CORA's, is not a containment.

## Inputs
* `sys` – linear parametric system
* `c` – offset of the system
* `params` – initial set, input set, initial and final time
* `options` – time step, Taylor order to start from, zonotope order
* `I` – box
* `K` – steps after which the sets from the box return to it

## Output
* the sets of the first run and those of the second one after the horizon, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinParamSys.reachZonoUnboundedFloat (sys : LinParamSys 𝕄𝒵[𝕋] n) (c : Vec 𝕋 n)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ)
    (options : LinearSys.ReachFloatOptions 𝕋) (I : Interval (Vec 𝕋 n)) (K : ℕ) :
    Option (List (LinearSys.StepSets (Zonotope (Vec 𝕋 n))) ×
      List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))) := do
  let first ← sys.reachZonoVaryingFloat c params options         -- from the initial set
  let tFinal := params.tFinal + K * ToRat.toRat options.Δt
  let second ← sys.reachZonoVaryingFloat c
    { params with X₀ := I.zonotope, tFinal := tFinal } options   -- from the box, K steps more
  guard (0 < K ∧ Contains.contains I params.X₀ = true)
  let RK ← second[K - 1]?                                        -- back in the box after K steps
  guard (Contains.contains I RK.Rtp = true)
  return (first, second.drop first.length)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

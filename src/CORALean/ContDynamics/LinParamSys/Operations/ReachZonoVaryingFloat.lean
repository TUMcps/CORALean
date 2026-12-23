module

public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachFloatInput
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoOrderFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ZonoStepsFloat

@[expose] public section

/-!
# Reachability with parameters that vary in a matrix zonotope, in floats

CORA's `linParamSys/initReach` and `post` at `'varParam'`: `A(t)` is any measurable signal in a
matrix zonotope, `B(t)` in another. The transition over a step is no exponential, but its
Peano–Baker terms lie in the powers taken factor by factor, so CORA's `expmIndMixed` holds it: here
`MatExp.expMatZonoEnclosure`, each order a matrix zonotope of its own. The first window is
`linComb(X₀, E X₀) ⊕ F X₀` plus the input solution of the hull of the inputs and the origin, which
holds what they add by any time of the step, so no correction of a constant input is needed. The
later windows are `E R ⊕ P` (`LinParamSys.zonoStepsFloat`).

## Inputs
* `sys` – system
* `c` – offset
* `params` – reachability parameters with inputs
* `options` – reachability options

## Output
* per step the set at its end and the set over it, or none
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

/-- The steps `0, …, N-1` of width `Δt` from `X₀` for every signal in `sys.A` and `sys.B`, under
inputs `params.U` in input coordinates wherever they sit; `c` is the offset `sys.c` in `𝕋`. -/
def LinParamSys.reachZonoVaryingFloat (sys : LinParamSys 𝕄𝒵[𝕋] n) (c : Vec 𝕋 n)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ)
    (options : LinearSys.ReachFloatOptions 𝕋) :
    Option (List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))) := do
  let X₀ := params.X₀                                               -- the paper's symbols
  let Δt := options.Δt
  let ρ := options.ρ
  let N ← Reach.steps params.tStart params.tFinal (ToRat.toRat Δt) -- (tFinal - tStart) / Δt ∈ ℕ
  let η ← sys.reachZonoOrderFloat Δt options.η                      -- η, raised until admissible
  let V := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B params.U  -- V = B U ⊕ c, in the
    ⊞ Zonotope.point c                                              -- state space
  let V₀ := LinComb.linComb (Zonotope.point fun _ => zero) V        -- the hull of 0 and V
  let E := (MatExp.expMatZonoEnclosure                              -- the transition over a step
    (Zonotope.matSmul Δt Δt sys.A) η).materialiseMat
  let P := Reduce.reduce (sys.inputSolutionZonoFloat Δt η V) ρ      -- the inputs over a step
  let R₀ := Reduce.reduce (sys.timeIntervalZonoFloat Δt η X₀        -- the first window
    ⊞ sys.inputSolutionZonoFloat Δt η V₀) ρ
  pure (LinParamSys.zonoStepsFloat E P ρ N X₀ R₀)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinParamSys.Operations.ConstInputSolutionFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachFloatInput
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoOrderFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ZonoStepsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmOneParamFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Reachability of a system with one uncertain parameter, step by step, in floats

CORA's `linParamSys/initReach` and `post` at constant parameters: `A` is a matrix zonotope of one
generator, and its exponential `MatExp.expmOneParam` [1, Thm. 1] is one too, so the entries of `A`
stay dependent. The first window is `linComb(X₀, e^{AΔt} X₀) ⊕ F X₀`, the constant
part `ũ` of the inputs over `[0, Δt]` and the solution of the centered inputs; every later window is
the exponential applied to the one before plus the input solution of a whole step, both reduced to
order `ρ`. The sets at the step times start at `X₀` and take the same step. No set where `A` has
another number of generators or no admissible order is found.

## Inputs
* `sys` – system
* `c` – offset
* `params` – reachability parameters with inputs
* `options` – reachability options

## Output
* per step the set at its end and the set over it, or none

## References

* [1] [M. Althoff and J. M. Dolan. "Reachability Computation of Low-Order Models for the Safety
      Verification of High-Order Road Vehicle Models". 2012 American Control Conference (ACC),
      2012.](../../../../../references/2012/althoff-acc-low-order-models.md)
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The first window: the free motion of `X₀`, the constant input over `[0, Δt]` and the solution
of the centered inputs. -/
@[step_of LinParamSys.reachZonoFloat]
def LinParamSys.step_reachZonoFirst (sys : LinParamSys 𝕄𝒵[𝕋] n) (Δt : 𝕋) (η : ℕ)
    (X₀ V : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let uc := ScalarCenter.centerVec (S := 𝒵[𝕋]) V                        -- ũ, the constant
  let U₀ := Recenter.recenter V                                         -- Ũ = V - ũ, holding 0
  sys.timeIntervalZonoFloat Δt η X₀ ⊞
    (LinParamSys.canonical (𝕄 := ℐ[𝕋]) sys.A.matInterval).constInputSolutionFloat Δt η uc ⊞
    sys.inputSolutionZonoFloat Δt η U₀


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The steps `0, …, N-1` of width `Δt` from `X₀` at every member of `sys.A`, under inputs
`params.U` in input coordinates wherever they sit; `c` is the offset `sys.c` in `𝕋`. -/
def LinParamSys.reachZonoFloat (sys : LinParamSys 𝕄𝒵[𝕋] n) (c : Vec 𝕋 n)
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
  let E ← MatExp.expmOneParam sys.A Δt η                            -- [e^{AΔt}]
  let P := Reduce.reduce (sys.inputSolutionZonoFloat Δt η V) ρ      -- the inputs over a step
  let R₀ := Reduce.reduce (sys.step_reachZonoFirst Δt η X₀ V) ρ     -- the first window
  pure (LinParamSys.zonoStepsFloat E P ρ N X₀ R₀)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

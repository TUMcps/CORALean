module

public import CORALean.ContDynamics.LinParamSys.Operations.Canonical
public import CORALean.ContDynamics.LinParamSys.Operations.ConstInputSolutionFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoOrderFloat
public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalOneParamFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ZonoStepsFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpmOneParamFloat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Reachability with one uncertain parameter in given state coordinates, in floats

The recurrence of `LinParamSys.reachZonoFloat` for `x' = A x + v`, `v` in the set `V` of the state
space. `e^{AΔt}` is the polynomial in the one parameter [1, Thm. 1]. The first window is
`linComb(X₀, e^{AΔt} X₀) ⊕ F X₀`, the constant part `ũ` of `V` over `[0, Δt]` and the solution of
the centered inputs. Every later window is the exponential applied to the one before plus the
input solution of a whole step, reduced to order `ρ`, and so are the sets at the step times
from `X₀`.

## Inputs
* `A` – matrix zonotope of the system, one generator
* `X₀` – initial set
* `V` – input set in the state space
* `Δt` – step size
* `η₀` – Taylor order, raised until it admits the step
* `ρ` – zonotope order
* `N` – number of steps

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

/-- The first window: the free motion of `X₀` by `E`, the constant input over `[0, Δt]` and the
solution of the centered inputs. -/
@[step_of LinParamSys.reachZonoStateFloat]
def LinParamSys.step_reachZonoFirst (A E : Zonotope (Mat 𝕋 n n)) (Δt : 𝕋) (η : ℕ)
    (X₀ V : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  let uc := ScalarCenter.centerVec (S := 𝒵[𝕋]) V                        -- ũ, the constant
  let U₀ := Recenter.recenter V                                         -- Ũ = V - ũ, holding 0
  LinParamSys.timeIntervalOneParamFloat A E Δt η X₀ ⊞
    (LinParamSys.canonical (𝕄 := ℐ[𝕋]) A.matInterval).constInputSolutionFloat Δt η uc ⊞
    (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) A).inputSolutionZonoFloat Δt η U₀


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `N` steps from `X₀` at every member of `A`; none without an admissible order or remainder. -/
def LinParamSys.reachZonoStateFloat (A : Zonotope (Mat 𝕋 n n)) (X₀ V : Zonotope (Vec 𝕋 n))
    (Δt : 𝕋) (η₀ ρ N : ℕ) : Option (List (LinearSys.StepSets (Zonotope (Vec 𝕋 n)))) := do
  let sys := LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) A
  let η ← sys.reachZonoOrderFloat Δt η₀                             -- η, raised until admissible
  let E ← MatExp.expmOneParam A Δt η                                -- [e^{AΔt}]
  let P := Reduce.reduce (sys.inputSolutionZonoFloat Δt η V) ρ      -- the inputs over a step
  let R₀ := Reduce.reduce (LinParamSys.step_reachZonoFirst A E Δt η X₀ V) ρ  -- the first window
  pure (LinParamSys.zonoStepsFloat E P ρ N X₀ R₀)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

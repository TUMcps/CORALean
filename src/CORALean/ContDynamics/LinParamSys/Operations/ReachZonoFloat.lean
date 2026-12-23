module

public import CORALean.ContDynamics.LinParamSys.Operations.ConstInputSolutionFloat
public import CORALean.ContDynamics.LinParamSys.Operations.InputSolutionZonoFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachFloatInput
public import CORALean.ContDynamics.LinParamSys.Operations.TimeIntervalZonoFloat
public import CORALean.ContSet.Zonotope.Float.Operations.AbsorbError
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.AdmissibleOrderFloat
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
order `ρ`. No set where `A` has another number of generators or no admissible order is found.

## Inputs
* `sys` – system
* `c` – offset
* `params` – reachability parameters with inputs
* `options` – reachability options

## Output
* the zonotope of every window, or none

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

/-- The first Taylor order from `max η 2` that both remainders of the first window admit. -/
@[step_of LinParamSys.reachZonoFloat]
def LinParamSys.step_reachZonoOrder (sys : LinParamSys 𝕄𝒵[𝕋] n) (Δt : 𝕋) (η : ℕ) : Option ℕ :=
  let a := MatExp.normUpperBound (Zonotope.matSmul Δt Δt sys.A).matInterval
  let b := MatExp.normUpperBound (Interval.smul Δt Δt sys.A.matInterval)
  MatExp.admissibleOrder (maximum a b) (max η 2) 4096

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

/-- The window after `R`: `e^{AΔt} R ⊕ P` to order `ρ`. The error box becomes generators first, as
every step would widen a box by `|e^{AΔt}|`. -/
@[step_of LinParamSys.reachZonoFloat]
def LinParamSys.step_reachZonoNext (E : Zonotope (Mat 𝕋 n n)) (P : Zonotope (Vec 𝕋 n)) (ρ : ℕ)
    (R : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Reduce.reduce (Zonotope.absorbError
    (Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) E R ⊞ P)) ρ

/-- `N` windows from the window `R`: `R`, the one after it, and so on. -/
@[step_of LinParamSys.reachZonoFloat]
def LinParamSys.step_reachZonoWindows (E : Zonotope (Mat 𝕋 n n)) (P : Zonotope (Vec 𝕋 n)) (ρ : ℕ) :
    ℕ → Zonotope (Vec 𝕋 n) → List (Zonotope (Vec 𝕋 n))
  | 0, _ => []
  | N + 1, R => R :: LinParamSys.step_reachZonoWindows E P ρ N
      (LinParamSys.step_reachZonoNext E P ρ R)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows `τ_0, …, τ_{N-1}` of width `Δt` from `X₀` at every member of `sys.A`, under inputs
`params.U` in input coordinates wherever they sit; `c` is the offset `sys.c` in `𝕋`. -/
def LinParamSys.reachZonoFloat (sys : LinParamSys 𝕄𝒵[𝕋] n) (c : Vec 𝕋 n)
    (params : Reach.InputParams (Zonotope (Vec 𝕋 n)) (Zonotope (Vec 𝕋 sys.m)) ℚ)
    (options : LinearSys.ReachFloatOptions 𝕋) : Option (List (Zonotope (Vec 𝕋 n))) := do
  let X₀ := params.X₀                                               -- the paper's symbols
  let Δt := options.Δt
  let ρ := options.ρ
  let N ← Reach.steps params.tStart params.tFinal (ToRat.toRat Δt) -- (tFinal - tStart) / Δt ∈ ℕ
  let η ← sys.step_reachZonoOrder Δt options.η                      -- η, raised until admissible
  let V := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B params.U  -- V = B U ⊕ c, in the
    ⊞ Zonotope.point c                                              -- state space
  let E ← MatExp.expmOneParam sys.A Δt η                            -- [e^{AΔt}]
  let P := Reduce.reduce (sys.inputSolutionZonoFloat Δt η V) ρ      -- the inputs over a step
  let R₀ := Reduce.reduce (sys.step_reachZonoFirst Δt η X₀ V) ρ     -- the first window
  pure (LinParamSys.step_reachZonoWindows E P ρ N R₀)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

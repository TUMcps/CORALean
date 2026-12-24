module

public import CORALean.ContDynamics.LinParamSys.Operations.ReachFloatInput
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoBalancedFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoOrderFloat
public import CORALean.ContDynamics.LinParamSys.Operations.ReachZonoStateFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.BalanceScalesFloat
public import CORALean.ContSet.Interval.Float.Operations.MagnitudeMat
public import CORALean.Global.StepOf

@[expose] public section

/-!
# Reachability of a system with one uncertain parameter, step by step, in floats

CORA's `linParamSys/initReach` and `post` at constant parameters: `A` is a matrix zonotope of one
generator, and its exponential `MatExp.expmOneParam` [1, Thm. 1] is one too, so the entries of `A`
stay dependent. The recurrence runs in the given states (`LinParamSys.reachZonoStateFloat`). Where
balanced states admit the step at a lower Taylor order, it runs in those
(`LinParamSys.reachZonoBalancedFloat`): a stiff system whose entries differ by orders of magnitude
has a small norm there. No set where `A` has another number of generators or no admissible order is
found.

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

/-- Whether `A'` admits the step at a Taylor order from `η₀` on at which `A` does not. -/
@[step_of LinParamSys.reachZonoFloat]
def LinParamSys.step_prefersBalanced (A A' : Zonotope (Mat 𝕋 n n)) (Δt : 𝕋) (η₀ : ℕ) : Bool :=
  match (LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) A').reachZonoOrderFloat Δt η₀ with
  | none => false
  | some η => ((LinParamSys.canonical (𝕄 := 𝕄𝒵[𝕋]) A).reachZonoOrderFloat Δt η 1).isNone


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
  let V := Mtimes.mtimes (𝕄 := 𝕄𝒵[𝕋]) (ContSet := 𝒵[𝕋]) sys.B params.U  -- V = B U ⊕ c, in the
    ⊞ Zonotope.point c                                              -- state space
  let σ := (MatExp.balanceScalesFloat sys.A.matInterval.magnitudeMat).sup -- scales that balance |A|
  let s : Vec 𝕋 n := (Interval.point σ).materialise.sup             -- stored
  if LinParamSys.step_prefersBalanced sys.A (MatExp.scaleConjMatZono s sys.A) Δt options.η then
    LinParamSys.reachZonoBalancedFloat s sys.A X₀ V Δt options.η ρ N
  else LinParamSys.reachZonoStateFloat sys.A X₀ V Δt options.η ρ N

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

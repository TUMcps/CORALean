module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyAdaptivePassFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachPolyLoopFloat
public import CORALean.ContSet.PolyZonotope.Float.Operations.Materialise
public import CORALean.ContSet.PolyZonotope.Float.Operations.ReduceCora
public import CORALean.Global.StepOf
public import CORALean.HybridDynamics.Definitions.RegionOptions
public import CORALean.HybridDynamics.Operations.FlowTubeFloat

@[expose] public section

/-!
# `NonlinearSys.FloatHessModel.polyTubeFloat`

The stay of a nonlinear flow in a location over polynomial zonotopes: every step starts from the end
set of the last one, linearized or polynomialized (`PolyStepMethod`), its error guess carried from
step to step from `0` on, and both sets of a step are reduced to order `options.ρ` as CORA's `post`
does. The last step has the length of the rest, and the steps end at the first set outside of the
invariant (`flowTubeFloat`).

## Inputs
* `fm` – float Hessian model of the flow
* `U` – input set
* `options` – step size, orders
* `method` – how a step is made
* `enlarge` – enlargement of the error, CORA's `1.1`
* `rounds` – iteration bound of a step's error loop
* `order` – order of equal exponent columns
* `exit` – test after which the stay ends
* `H` – horizon
* `X₀` – start set
* `fuel` – number of steps at most

## Output
* the windows of the stay; none if a step fails or the fuel is spent
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One step from a set and its error guess: the sets over it and at its end, reduced, and the end
set with the error found. -/
@[step_of NonlinearSys.FloatHessModel.polyTubeFloat]
def NonlinearSys.FloatHessModel.step_polyTubeWindow (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋)
    (method : NonlinearSys.PolyStepMethod 𝕋) (enlarge : 𝕋) (rounds : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (r : PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n) :
    Option ((PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n)) ×
      (PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n)) :=
  -- the sets over the step and at its end, and the error of the loop
  let out : Option (PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n) × Vec 𝕋 n) := match method with
    | .lin tensor3 => fm.linReachPolyLoopFloat U options enlarge rounds r.1 r.2 none order tensor3
    | .poly redFactor p =>
      (fm.linReachPolyAdaptivePassFloat U options enlarge redFactor p rounds r.1
        fun i => mulUp enlarge (r.2 i)).map fun P => (P.Rti, P.Rtp, P.trueError)
  out.map fun o =>
    let red := fun S : PolyZonotope (Vec 𝕋 n) => (S.reduceCora options.ρ order).1.materialise
    let Rtp := red o.2.1
    ((red o.1, Rtp), (Rtp, (Interval.point o.2.2).materialise.inf))


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows of the stay from `X₀` under `ẋ = f(x, u)`, `u ∈ U`, up to `H` or up to `exit`. -/
def NonlinearSys.FloatHessModel.polyTubeFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋)
    (method : NonlinearSys.PolyStepMethod 𝕋) (enlarge : 𝕋) (rounds : ℕ)
    (order : ℕ → Array (Array ℕ) → Array ℕ) (exit : PolyZonotope (Vec 𝕋 n) → Bool) (H : 𝕋)
    (X₀ : PolyZonotope (Vec 𝕋 n)) (fuel : ℕ) :
    Option (List (FlowWindow (PolyZonotope (Vec 𝕋 n)) 𝕋)) :=
  if !ltStrict zero options.Δt then none else
  flowTubeFloat (fm.step_polyTubeWindow U options method enlarge rounds order)
    (fun h r => if !ltStrict zero h then none else                   -- the last step, `h` long
      (fm.step_polyTubeWindow U { options with Δt := h } method enlarge rounds order r).map
        Prod.fst)
    exit options.Δt H X₀ fuel (X₀, fun _ => zero)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

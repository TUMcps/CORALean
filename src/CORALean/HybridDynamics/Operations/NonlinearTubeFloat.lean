module

public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContSet.ZonoBundle.Float.Operations.Basic
public import CORALean.HybridDynamics.Operations.FlowTubeFloat

@[expose] public section

/-!
# `NonlinearSys.FloatHessModel.tubeFloat`

The stay of a nonlinear flow in a location, by conservative linearization: every member of the start
bundle is stepped on its own (`linReachLoopFloat`), its error guess carried from step to step from
`0` on, and both sets of a step are reduced as CORA's `post` does. The last step has the length of
the rest, and the steps end at the first set outside of the invariant (`flowTubeFloat`).

## Inputs
* `fm` – float Hessian model of the flow
* `U` – input set
* `options` – step size, orders
* `enlarge` – enlargement of the error, CORA's `1.1`
* `rounds` – iteration bound of a step's error loop
* `exit` – test after which the stay ends
* `H` – horizon
* `X₀` – start bundle
* `fuel` – number of steps at most

## Output
* the windows of the stay; none if a step fails or the fuel is spent
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- One step of every member from its set and its error guess: the bundles of the sets over it and
at its end, and the reduced end sets with the errors. -/
@[step_of NonlinearSys.FloatHessModel.tubeFloat]
def NonlinearSys.FloatHessModel.step_tubeWindow (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (rounds : ℕ)
    (rs : List (Zonotope (Vec 𝕋 n) × Vec 𝕋 n)) :
    Option ((ZonoBundle (Vec 𝕋 n) × ZonoBundle (Vec 𝕋 n)) ×
      List (Zonotope (Vec 𝕋 n) × Vec 𝕋 n)) :=
  let red := fun Z : Zonotope (Vec 𝕋 n) => (Reduce.reduce Z options.ρ).materialise
  (rs.mapM fun r =>
    (fm.linReachLoopFloat U options enlarge rounds r.1 r.2 none .closedForm).map fun o =>
      (red o.1, red o.2.1, o.2.2)).map fun out =>
    ((ZonoBundle.ofList (out.map fun o => o.1), ZonoBundle.ofList (out.map fun o => o.2.1)),
      out.map fun o => o.2)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The windows of the stay from `X₀` under `ẋ = f(x, u)`, `u ∈ U`, up to `H` or up to `exit`. -/
def NonlinearSys.FloatHessModel.tubeFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (rounds : ℕ)
    (exit : ZonoBundle (Vec 𝕋 n) → Bool) (H : 𝕋) (X₀ : ZonoBundle (Vec 𝕋 n)) (fuel : ℕ) :
    Option (List (FlowWindow (ZonoBundle (Vec 𝕋 n)) 𝕋)) :=
  if !ltStrict zero options.Δt then none else
  flowTubeFloat (fm.step_tubeWindow U options enlarge rounds)
    (fun h rs => if !ltStrict zero h then none else                  -- the last step, `h` long
      (fm.step_tubeWindow U { options with Δt := h } enlarge rounds rs).map fun w => w.1)
    exit options.Δt H X₀ fuel ((List.ofFn X₀.Z).map fun Z => (Z, fun _ => zero))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

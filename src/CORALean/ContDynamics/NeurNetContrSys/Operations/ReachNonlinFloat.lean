module

public import CORALean.ContDynamics.NeurNetContrSys.Operations.AppendU2X
public import CORALean.ContDynamics.NeurNetContrSys.Operations.AugmentNonlin
public import CORALean.ContDynamics.NonlinearSys.Operations.LinReachLoopFloat
public import CORALean.ContSet.Zonotope.Float.Operations.Project
public import CORALean.ContSet.Zonotope.Float.Operations.Reduce
public import CORALean.Global.StepOf

@[expose] public section

/-!
# A neural-network-controlled nonlinear plant, reached in floats: `neurNetContrSys/reach`

CORA's `neurNetContrSys/reach` at a `nonlinearSys` and zonotopes, in `𝕋`. Each control period joins
the state set with the network's image (`jt`, CORA's `evaluate_` and `aux_appendU2X`), runs one
`linReachLoopFloat` of the augmented plant `augmentNonlin` per step size of the period from it, each
handing its abstraction error to the next, the first guessing from zero (`initReach`), every set
reduced to order `ρ` (`post`), and projects the sets to the plant's states; the next period starts
from the last end set. The step sizes are given per period, so that they can add up to it and to the
horizon exactly (`Reach.periods`). The network's part is the caller's `jt`, `NeurNetContrSys.joint`
of the network's enclosure (`reachClosedLoopFloat_outer` holds it to `[x; π(x)]`).

## Inputs
* `fm` – float Hessian model of the augmented plant
* `jt` – joint enclosure of a state and the network's output
* `U_ext` – external input zonotope
* `options` – reachability options of a step, its size replaced
* `enlarge` – enlargement of the error, CORA's `1.1`
* `fuel` – iteration bound of each step's loop
* `step` – linear step

## Output
* the sets over and at the end of every step, a list per control period, or none

## References

* [1] [N. Kochdumper, C. Schilling, M. Althoff and S. Bak. "Open- and Closed-Loop Neural Network
      Verification using Polynomial Zonotopes". arXiv preprint arXiv:2207.02715,
      2022.](../../../../../references/2022/kochdumper-arxiv-nn-polyzono.md)
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       13-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m e : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The sets of one loop step per step size from `R`, each guessing from the last one's error `err`:
over the step and at its end, both reduced; or `none` if one of them fails. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopFloat]
def NonlinearSys.FloatHessModel.step_periodFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (U : Zonotope (Vec 𝕋 m)) (options : LinearSys.ReachFloatOptions 𝕋) (enlarge : 𝕋) (fuel : ℕ)
    (step : NonlinearSys.LinearStep) :
    List 𝕋 → Zonotope (Vec 𝕋 n) → Vec 𝕋 n →
      Option (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n)))
  | [], _, _ => some []
  | Δt :: Δts, R, err => do
    -- the sets of the step with its error, then both reduced to order `ρ`
    let S ← fm.linReachLoopFloat U { options with Δt := Δt } enlarge fuel R err none step
    let Rt := (S.2.1.reduce options.ρ).materialise
    let rest ← fm.step_periodFloat U options enlarge fuel step Δts Rt S.2.2
    pure (((S.1.reduce options.ρ).materialise, Rt) :: rest)

/-- A set of the augmented system as one of the plant's states. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopFloat]
def step_plantStates (Z : Zonotope (Vec 𝕋 (n + m))) : Zonotope (Vec 𝕋 n) :=
  (Z.project (Fin.castAdd m)).materialise

/-- The set at the end of a period, the last step's end set; the start set `X` of no steps. -/
@[step_of NonlinearSys.FloatHessModel.reachClosedLoopFloat]
def step_periodEnd (X : Zonotope (Vec 𝕋 n)) (W : List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))) :
    Zonotope (Vec 𝕋 n) :=
  (W.getLast?.map (·.2)).getD X


-- =====================================  MAIN DEFINITION  ====================================== --

/-- [1, Alg. 2] over the control periods of the steps `Δtss` from a state set, at the augmented
plant `fm` of `n` states and `m` network outputs: the plant's sets of every step, period by period,
or `none`. -/
def NonlinearSys.FloatHessModel.reachClosedLoopFloat
    (fm : NonlinearSys.FloatHessModel 𝕋 (n + m) e)
    (jt : Zonotope (Vec 𝕋 n) → Option (Zonotope (Vec 𝕋 (n + m))))
    (U_ext : Zonotope (Vec 𝕋 e)) (options : LinearSys.ReachFloatOptions 𝕋)
    (enlarge : 𝕋) (fuel : ℕ) (step : NonlinearSys.LinearStep) :
    List (List 𝕋) → Zonotope (Vec 𝕋 n) →
      Option (List (List (Zonotope (Vec 𝕋 n) × Zonotope (Vec 𝕋 n))))
  | [], _ => some []
  | Δts :: Δtss, X => do
    -- 3-4. the joint set of `X` and the network's image `Y`, `R̂(tᵢ) ← R(tᵢ) × Y`
    let J ← jt X
    -- 6. `R̂(tᵢ₊₁)` by the reachable-set step, one loop step per step size
    let Ŵ ← fm.step_periodFloat U_ext options enlarge fuel step Δts J (fun _ => zero)
    -- 7. project back, `R(tᵢ₊₁) ← proj(R̂(tᵢ₊₁))`
    let W := Ŵ.map fun S => (step_plantStates S.1, step_plantStates S.2)
    -- the periods after it, from the set at its end
    let rest ← fm.reachClosedLoopFloat jt U_ext options enlarge fuel step Δtss (step_periodEnd X W)
    pure (W :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

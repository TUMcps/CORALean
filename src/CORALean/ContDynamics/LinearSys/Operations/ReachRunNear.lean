module

public import CORALean.ContDynamics.LinearSys.Operations.InitReachNear
public import CORALean.ContDynamics.LinearSys.Operations.PostNear
public import CORALean.ContDynamics.LinearSys.Operations.StepMatricesNear
public import CORALean.ContSet.Zonotope.Float.Operations.IsCentered

@[expose] public section

/-!
# The reachable sets of the first steps in CORA.cpp's order

`initReach` followed by `k` calls of `post`: the sets over the steps and at their ends. The input
set must be centered at `0`, else the set over the first step would miss its start and nothing is
returned.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `η` – Taylor order
* `e` – stored exponential of the step
* `ρ` – zonotope order
* `wf` – whether the algorithm is wrapping-free
* `X` – start set
* `V` – time-varying input
* `p` – constant input, if any
* `k` – number of later steps

## Output
* steps in their order
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `k` calls of `post`. -/
@[step_of LinearSys.reachRunNear]
def LinearSys.step_postRun (e : Mat 𝕋 n n) (E : Interval (Mat 𝕋 n n)) (ρ : ℕ) (wf : Bool) :
    ℕ → LinearSys.ReachStateNear 𝕋 n → List (LinearSys.ReachStepNear 𝕋 n)
  | 0, _ => []
  | k + 1, st => let r := LinearSys.postNear e E ρ wf st; r :: LinearSys.step_postRun e E ρ wf k
      r.state


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The first step and `k` later ones, none for an input set not seen to hold `0`. -/
def LinearSys.reachRunNear (sys : LinearSys 𝕋 n) (Δt : 𝕋) (η : ℕ) (e : Mat 𝕋 n n) (ρ : ℕ)
    (wf : Bool) (X : Zonotope (Vec 𝕋 n)) (V : Zonotope (Vec 𝕋 n))
        (p : Option (Zonotope (Vec 𝕋 n))) (k : ℕ) :
    Option (List (LinearSys.ReachStepNear 𝕋 n)) := do
  if !V.isCentered then none
  let M ← sys.stepMatricesNear Δt η
  let r := sys.initReachNear Δt η e ρ wf M X V p
  pure (r :: LinearSys.step_postRun e M.E ρ wf k r.state)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

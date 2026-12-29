module

public import CORALean.ContDynamics.NonlinearSys.Operations.Rk4StepFloat
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# `simulate` of a neural-network controlled system (CORA.cpp's `NeurNetContrSys::simulate`)

Each control period reads the controller at the state at its start and holds this input while the
plant runs through the inner steps of the period by the classical Runge-Kutta method. The run is a
numerical approximation: it encloses nothing.

## Inputs
* `ctrl` – the plant input of the controller at a state, `none` where it has none
* `f` – slope of the plant at a state and an input
The further arguments are the state of the recursion: per control period left its inner steps, each
a step size and a number of integration steps, and the state.

## Output
* the states at the ends of the inner steps, the start first; `none` if a value is missing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states of the closed loop: the input read at the start of a period is held for its inner
steps. -/
def NeurNetContrSys.simulateRk4Float (ctrl : Vector 𝕋 n → Option (Vector 𝕋 m))
    (f : Vector 𝕋 m → Vector 𝕋 n → Option (Vector 𝕋 n)) :
    List (List (𝕋 × ℕ)) → Vector 𝕋 n → Option (List (Vector 𝕋 n))
  | [], x => some [x]
  | period :: rest, x => do
    let u ← ctrl x
    -- the states of the inner steps, the last one first
    let states ← period.foldlM (fun (states : Vector 𝕋 n × List (Vector 𝕋 n)) step => do
      let y ← (fun o => o.bind (NonlinearSys.rk4StepFloat (f u) step.1))^[step.2] (some states.1)
      pure (y, states.1 :: states.2)) (x, [])
    let later ← NeurNetContrSys.simulateRk4Float ctrl f rest states.1
    pure (states.2.reverse ++ later)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

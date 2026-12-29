module

public import CORALean.ContDynamics.NonlinearSys.Operations.Rk4StepFloat
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# `simulate` by the classical Runge-Kutta method (CORA.cpp's `runge_kutta4`)

Each sampling step is `substeps` steps of size `h` of the method of order four for `x' = f(x)`
(`rk4StepFloat`). The run is a numerical approximation: it encloses nothing.

## Inputs
* `f` – slope, `none` where it cannot be evaluated
* `h` – size of an integration step
* `substeps` – integration steps per sampling step

The further arguments are the state of the recursion: the sampling steps left and the state.

## Output
* the states at the sampling times, `none` if a slope is missing
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The states at the `steps + 1` sampling times. -/
def NonlinearSys.simulateRk4Float (f : Vector 𝕋 n → Option (Vector 𝕋 n)) (h : 𝕋)
    (substeps : ℕ) : ℕ → Vector 𝕋 n → Option (List (Vector 𝕋 n))
  | 0, x => some [x]
  | steps + 1, x => do
    let y ← (fun o => o.bind (NonlinearSys.rk4StepFloat f h))^[substeps] (some x)
    let rest ← NonlinearSys.simulateRk4Float f h substeps steps y
    pure (x :: rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

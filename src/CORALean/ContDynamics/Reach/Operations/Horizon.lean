module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# The end of the whole steps that cover a horizon

CORA.cpp's `priv_num_steps`: `N = ⌈(tFinal - tStart) / timeStep⌉` whole steps, here without its
slack `10⁻⁹`, in ℚ. The reach algorithms take `N` from `Reach.steps`, which wants a horizon of `N`
steps exactly; the doubles `0.7` and `0.1` have none, but the horizon `tStart + N timeStep` always
does, and it is `tFinal` itself where the steps divide it.

## Inputs
* `tStart` – start time
* `tFinal` – final time
* `timeStep` – step size

## Output
* the first multiple of the step from `tStart` on that is not before `tFinal`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `tStart + ⌈(tFinal - tStart) / timeStep⌉ timeStep`; `tFinal` for a negative horizon. -/
def Reach.horizon (tStart tFinal timeStep : ℚ) : ℚ :=
  if tFinal < tStart then tFinal
  else tStart + ⌈(tFinal - tStart) / timeStep⌉₊ * timeStep

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

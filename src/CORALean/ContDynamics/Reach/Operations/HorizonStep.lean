module

public import CORALean.Global.Float.CeilAt
public import CORALean.Global.Float.Instances.Dyadic.Operations.ToRat
public import CORALean.Global.Float.NearestDyadic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# CORA.cpp's `horizon_step`: the step size whose steps reach the time horizon

A reach over `[tStart, tFinal]` takes `N = ⌈(tFinal - tStart) / h - 1e-9⌉` steps of `h`, the count
rounded to nearest as CORA.cpp rounds it. Where `N h` is below the horizon in exact arithmetic, the
least double `h' ≥ h` with `N h'` at least the horizon replaces `h`. The value only steers: a proven
reach is sound at any step size.

## Inputs
* `h` – the step size, a double
* `tStart` – start time, a double
* `tFinal` – time horizon, a double

## Output
* the step size and the count of steps; `h` itself and `0` where the input gives no count
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

namespace Reach


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `⌈(tFinal - tStart) / h - 1e-9⌉`, every operation rounded to the nearest double. -/
@[step_of horizonStep]
def step_stepCount (h tStart tFinal : ℚ) : ℤ :=
  let near := fun q : ℚ => (nearestDyadic q).toRat
  ⌈near (near (near (tFinal - tStart) / h) - near (1 / 1000000000))⌉


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `horizon_step`: the step size and the count of its steps. -/
def horizonStep (h tStart tFinal : ℚ) : ℚ × ℕ :=
  let count := step_stepCount h tStart tFinal
  -- an invalid step or horizon is left to the check of the algorithm
  if 0 < h ∧ 0 < (nearestDyadic (tFinal - tStart)).toRat ∧ 1 ≤ count ∧ count < 2147483647 then
    let n := count.toNat
    -- the steps reach the horizon exactly, or the least double above `h` whose steps do
    if h * n < tFinal - tStart then ((ceilAt 53 (-1074) ((tFinal - tStart) / n)).toRat, n)
    else (h, n)
  else (h, 0)

end Reach

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

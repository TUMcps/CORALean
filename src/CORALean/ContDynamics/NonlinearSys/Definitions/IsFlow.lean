module

public import CORALean.ContDynamics.NonlinearSys.NonlinearSys

@[expose] public section

/-!
# `NonlinearSys.IsFlow`: the flows of `ẋ = f(x, u)`

A curve on `[0, T]` that solves `ẋ = f(x, u)` for some input `u(t) ∈ U`, a trajectory
(`NonlinearSys.IsTrajectory`) from wherever it starts; nothing is said of an invariant.

## Inputs
* `sys` – nonlinear system
* `U` – input set
* `T` – length
* `x` – curve

## Output
* the statement that `x` is a flow
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `x` on `[0, T]` solves `ẋ = f(x, u)` for some input in `U`. -/
def NonlinearSys.IsFlow (sys : NonlinearSys n m) (U : Set (Vec ℝ m)) (T : ℝ) (x : ℝ → Vec ℝ n) :
    Prop :=
  ∃ u y, sys.IsTrajectory (S := ExactSet) (Set.Icc 0 T) {x 0} U x u y

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

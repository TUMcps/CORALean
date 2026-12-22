module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.Global.Interfaces

@[expose] public section

/-!
# `LinearSys.IsFlow`: the flows of `ẋ = A x + v`

A curve on `[0, T]` that solves `ẋ = A x + v` for some input `v(t) ∈ V`, a canonical trajectory
(`LinearSys.IsCanonicalTrajectory`) from wherever it starts; nothing is said of an invariant.

## Inputs
* `sys` – linear system
* `V` – input set in the state space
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

variable {𝕋 : Type} [Scalar 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `x` solves `ẋ = A x + v` on `[0, T]` for an input `v` in `V`. -/
def LinearSys.IsFlow (sys : LinearSys 𝕋 n) (V : Set (Vec ℝ n)) (T : ℝ) (x : ℝ → Vec ℝ n) : Prop :=
  ∃ v : ℝ → Vec ℝ n, sys.IsCanonicalTrajectory (S := ExactSet) (Set.Icc 0 T) {x 0} V x v

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

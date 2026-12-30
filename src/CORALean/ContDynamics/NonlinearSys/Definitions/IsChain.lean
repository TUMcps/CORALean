module

public import CORALean.ContDynamics.NonlinearSys.Definitions.TrajSegment
public import CORALean.ContDynamics.NonlinearSys.NonlinearSys

@[expose] public section

/-!
# The exact states at the ends of the segments of a trajectory

Each segment is a run of `ẋ = f(x, u)` with the segment's constant input over `steps · Δt`, started
where the one before ended, or at the segment's `restart` point; `ends` are the states at the ends.

## Inputs
* `sys` – system
* `steps` – steps per segment

## Output
* whether `ends` are the exact states
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The exact states at the ends of the segments. -/
def NonlinearSys.IsChain (sys : NonlinearSys n m) (steps : ℕ) :
    List (NonlinearSys.TrajSegment 𝕋 n m) → Vec ℝ n → List (Vec ℝ n) → Prop
  | [], _, ends => ends = []
  | s :: segs, z, ends => ∃ (x : ℝ → Vec ℝ n) (u : ℝ → Vec ℝ m) (y : ℝ → Vec ℝ sys.q)
      (e : Vec ℝ n) (rest : List (Vec ℝ n)),
      sys.IsTrajectory (S := ExactSet)
        (Set.Icc 0 ((steps : ℝ) * SoundFloatArithmetic.toReal s.Δt))
        {s.restart.elim z toRealVec} {toRealVec s.u} x u y ∧
      x ((steps : ℝ) * SoundFloatArithmetic.toReal s.Δt) = e ∧ ends = e :: rest ∧
        IsChain sys steps segs e rest

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

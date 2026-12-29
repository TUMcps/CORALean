module

public import CORALean.Global.Float.RatUp
public import CORALean.Specification.STL.Definitions.Tree

@[expose] public section

/-!
# Exact step counting of the windows of a formula

`consistentTimeStep` counts every bound `t` of a window in steps of `dt` and writes a count back as
a time, both in float arithmetic. `IsExactStepBound` says that this is exact for the bound, and that
the tolerance of a whole number of steps only takes counts that are whole; `HasExactSteps` says so
for every bound of a formula. It holds for bounds on a grid of a power of two.

## Inputs
* `tol` – the tolerance of a whole number of steps
* `dt` – time step
* `t` – bound
* `φ` – formula

## Output
* whether the step counting is exact
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- ========================================  MAIN TYPE  ========================================= --

/-- The count of steps of the bound `t` and the times of the whole counts next to it are exact. -/
structure STL.IsExactStepBound (tol dt t : 𝕋) : Prop where
  /-- the count is the quotient -/
  count : toReal (mulUp (divUp one dt) t) = toReal t / toReal dt
  /-- a whole count next to the quotient is written back exactly -/
  time : ∀ k : ℤ, |(k : ℝ) - toReal (mulUp (divUp one dt) t)| < 1 →
    toReal (mulUp (if 0 ≤ k then ratUp (k : ℚ) else neg (ratUp ((-k : ℤ) : ℚ))) dt)
      = k * toReal dt
  /-- the tolerance takes whole counts only -/
  whole : ∀ k : ℤ, |(k : ℝ) - toReal (mulUp (divUp one dt) t)| ≤ toReal tol →
    (k : ℝ) = toReal (mulUp (divUp one dt) t)


/-- Every bound of a window of the formula is exact. -/
def STL.Tree.HasExactSteps (tol dt : 𝕋) : STL.Tree 𝕋 𝕋 n → Prop
  | .tt | .ff | .cmp _ _ _ => True
  | .not φ => φ.HasExactSteps tol dt
  | .and φ ψ | .or φ ψ => φ.HasExactSteps tol dt ∧ ψ.HasExactSteps tol dt
  | .until a b φ ψ | .release a b φ ψ => STL.IsExactStepBound tol dt a ∧
      STL.IsExactStepBound tol dt b ∧ φ.HasExactSteps tol dt ∧ ψ.HasExactSteps tol dt
  | .finally a b φ | .globally a b φ => STL.IsExactStepBound tol dt a ∧
      STL.IsExactStepBound tol dt b ∧ φ.HasExactSteps tol dt
  | .next a φ => STL.IsExactStepBound tol dt a ∧ φ.HasExactSteps tol dt

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

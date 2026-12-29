module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# What `trajectoryError` returns

The three outputs `[E_err, c_tilde, d_tilde]` of CORA's `linearSys/trajectoryError` [1]. CORA
documents the last two as `?`; `LinearSys.trajectoryErrorFloat_outer` says what they hold: along the
normal `n` of a halfspace the error of the trajectory from `x₀` is `c̃ · x₀ − d̃`, with a
coefficient `c̃` and an offset `d̃` that do not depend on `x₀`.

## Inputs
* `𝕋` – scalar type
* `n` – number of states

## Output
* the error set and the bounds of the coefficient and of the offset

## References

* [1] `contDynamics/@linearSys/trajectoryError.m`
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- `[E_err, c_tilde, d_tilde]` of `trajectoryError`. -/
structure LinearSys.TrajectoryErrorSets (𝕋 : Type) (n : ℕ) where
  /-- `E_err`, the set of the errors. -/
  error : Zonotope (Vec 𝕋 n)
  /-- `c_tilde`, the box of the coefficient of the start. -/
  coefficient : Interval (Vec 𝕋 n)
  /-- `d_tilde`, the interval of the offset. -/
  offset : Interval (Vec 𝕋 1)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

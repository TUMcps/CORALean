module

public import CORALean.ContDynamics.LinearSys.LinearSys
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# The matrices of one step

The remainder bound, the correction matrices, the enclosure of `e^{AΔt}` and the Taylor terms of
the integral, as `LinearSys.stepMatricesNear` computes them.

## Inputs
* `𝕋` – format of the floats
* `n` – dimension

## Output
* structure of the parts
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The matrices of a step of the size `Δt`. -/
structure LinearSys.StepMatricesNear (𝕋 : Type) (n : ℕ) where
  /-- The bound of the entrywise remainder of the exponential. -/
  W : Mat 𝕋 n n
  /-- The correction matrix of the state. -/
  F : Interval (Mat 𝕋 n n)
  /-- The correction matrix of the constant input. -/
  G : Interval (Mat 𝕋 n n)
  /-- An enclosure of `e^{AΔt}`. -/
  E : Interval (Mat 𝕋 n n)
  /-- The stored terms `A^i Δt^(i+1) / (i+1)!`. -/
  T : ℕ → Mat 𝕋 n n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

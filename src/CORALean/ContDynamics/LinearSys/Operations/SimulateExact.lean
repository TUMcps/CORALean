module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `LinearSys.simulateExact`

The points of CORA.cpp's default simulation of a linear system (algorithm `exact`): the state with
the constant input appended, mapped once per time step by the exponential of `[A B; 0 0] Δt`, which
is an input. CORA.cpp computes it once; the recursion rounds down, its order at round-to-nearest.

## Inputs
* `E` – the matrix of a step
* `z` – the start point, the input appended

## Output
* for `k` steps, the `k + 1` points, at the times `0, Δt, …, kΔt`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {N : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The points `z, E z, E (E z), …`, `k + 1` of them. -/
def LinearSys.simulateExact (E : Mat 𝕋 N N) (z : Vec 𝕋 N) : ℕ → List (Vec 𝕋 N)
  | 0 => [z]
  | k + 1 => z :: LinearSys.simulateExact E (mulVecDown E z) k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

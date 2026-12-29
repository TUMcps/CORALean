module

public import CORALean.Global.Interfaces

@[expose] public section

/-!
# The halfspaces of a backward set during its steps

After `N` steps: the normals `C e^{A N Δt}` of the target up to a row error `spread` in the 1-norm,
and the offsets changed by the inputs and the disturbances of the steps.

## Inputs
* `𝕋` – scalar type
* `k` – number of halfspaces
* `n` – number of states

## Output
* the halfspaces after some steps
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The halfspaces after some steps. -/
structure LinearSys.BackReachRows (𝕋 : Type) (k n : ℕ) where
  /-- The computed normals. -/
  normal : Mat 𝕋 k n
  /-- A bound of the 1-norm of the error of each normal. -/
  spread : Vec 𝕋 k
  /-- The offsets. -/
  offset : Vec 𝕋 k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

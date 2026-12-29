module

public import CORALean.Global.Interfaces

@[expose] public section

/-!
# The polytope at the end of a step of the inner reach

What `NonlinearSys.innerCutFloat` returns: the halfspaces of the image of the start polytope,
reduced by the error of the step (`normal`, `offset₀`), the offsets reduced further by the rounding
of the image (`offset`), and the box `[-radius, radius]` about `center` that holds the error.

## Inputs
* `𝕋` – scalar type
* `k` – number of halfspaces
* `n` – number of states

## Output
* the polytope of the end of the step and the box of its error
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The polytope `normal y ≤ offset` at the end of the step. -/
structure NonlinearSys.InnerCut (𝕋 : Type) (k n : ℕ) where
  /-- The normals, `C M⁻¹` up to rounding. -/
  normal : Mat 𝕋 k n
  /-- The offsets less the error of the step. -/
  offset₀ : Vec 𝕋 k
  /-- The offsets less the rounding of the normals too. -/
  offset : Vec 𝕋 k
  /-- The center of the error. -/
  center : Vec 𝕋 n
  /-- Its radius. -/
  radius : Vec 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

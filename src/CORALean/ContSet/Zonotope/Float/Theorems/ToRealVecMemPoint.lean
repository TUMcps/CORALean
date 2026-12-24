module

public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# A stored point lies in its zonotope

The point `c` of floats lies in `Zonotope.point c`.

## Inputs
* `c` – point

## Hypotheses
* none

## Conclusion
* point in its zonotope
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic ContSet Pointwise Matrix

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.toRealVec_mem_point (c : Vec 𝕋 n) : toRealVec c ∈ (Zonotope.point c).toSet := by
  rw [Zonotope.toSet_point]; exact rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

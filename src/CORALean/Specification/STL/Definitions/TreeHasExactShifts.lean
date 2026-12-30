module

public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `STL.Tree.HasExactShifts`

The points that `next` moves outside every window are sums without a rounding error.

## Inputs
* none

## Output
* whether the moved points are exact
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The points that `next` moves outside every window are exact sums. -/
def STL.Tree.HasExactShifts : STL.Tree 𝕋 𝕋 n → 𝕋 → Prop
  | .not φ, t => φ.HasExactShifts t
  | .and φ ψ, t => φ.HasExactShifts t ∧ ψ.HasExactShifts t
  | .or φ ψ, t => φ.HasExactShifts t ∧ ψ.HasExactShifts t
  | .next a φ, t =>
    SoundFloatArithmetic.toReal (addUp a t)
        = SoundFloatArithmetic.toReal a + SoundFloatArithmetic.toReal t ∧
      φ.HasExactShifts (addUp a t)
  | _, _ => True

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Specification.STL.Definitions.Tree
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Every time bound of a formula lies in `[0, T]`

## Inputs
* `T` – the largest bound

## Output
* whether all bounds lie in the range
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every time bound of the formula lies in `[0, T]`. -/
def STL.Tree.HasBoundsIn (T : ℝ) : STL.Tree 𝕋 𝕋 n → Prop
  | .tt | .ff | .cmp _ _ _ => True
  | .not φ => φ.HasBoundsIn T
  | .and φ ψ | .or φ ψ => φ.HasBoundsIn T ∧ ψ.HasBoundsIn T
  | .until a b φ ψ | .release a b φ ψ => (0 ≤ toReal a ∧ toReal a ≤ T) ∧
      (0 ≤ toReal b ∧ toReal b ≤ T) ∧ φ.HasBoundsIn T ∧ ψ.HasBoundsIn T
  | .finally a b φ | .globally a b φ => (0 ≤ toReal a ∧ toReal a ≤ T) ∧
      (0 ≤ toReal b ∧ toReal b ≤ T) ∧ φ.HasBoundsIn T
  | .next a φ => (0 ≤ toReal a ∧ toReal a ≤ T) ∧ φ.HasBoundsIn T

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

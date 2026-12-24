module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Specification.SyntaxTree.Definitions.ShapeFloat

@[expose] public section

/-!
# The value of an expression

The function an expression stands for, its stored numbers read as reals. It is not computable since
the elementary functions are not.

## Inputs
* none

## Output
* function of the variables
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The value at `x`; not computable since the elementary functions are not. -/
noncomputable def SyntaxTree.Shape.eval : SyntaxTree.Shape 𝕋 n → (Fin n → ℝ) → ℝ
  | .var i, x => x i
  | .unary op s, x => op.fn (s.eval x)
  | .binary op s₁ s₂, x => op.fn (s₁.eval x) (s₂.eval x)
  | .numLeft op c s, x => op.fn (toReal c) (s.eval x)
  | .numRight op s c, x => op.fn (s.eval x) (toReal c)

variable [ToRat 𝕋]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

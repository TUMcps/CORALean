module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CORALean.NN.Layers.Definitions.Relaxation

@[expose] public section

/-!
# The elementary activations of a softmax's graph

`exp` (with the depth of its reduction), `1 / max(x, 1)`, `x³`, `1 / x` and the ReLU: CORA.cpp's
activations whose output boxes a later layer may read, and those that read them.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- An elementary activation; `exp`'s `k` is the depth of its reduction. -/
inductive GraphElementary where
  | exp (k : ℕ)
  | reciprocal
  | cube
  | inverse
  | relu

/-- The exact function. -/
noncomputable def GraphElementary.apply : GraphElementary → ℝ → ℝ
  | .exp _ => Real.exp
  | .reciprocal => fun x => 1 / max x 1
  | .cube => fun x => x ^ 3
  | .inverse => fun x => 1 / x
  | .relu => fun x => max x 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

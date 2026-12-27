module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# The line of a ReLU at a slope

What the zonotope's pass through a ReLU keeps of a neuron with the bounds `l`, `u`: whether it
crosses zero (`l < 0 < u`), the slope of its line and `gap`, the width `h` of `relu(x) - slope x`
over `[l, u]`. The line has the offset and the error `h / 2`. Over ℝ the test is a proposition
(`ReluLine ℝ Prop`); on floats the numbers are brackets and the test may stay open
(`ReluLine (Bracket 𝕋) (Option Bool)`).
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The bounds of a neuron, whether it crosses zero, and its line. -/
structure ReluLine (S C : Type) where
  /-- The lower bound. -/
  l : S
  /-- The upper bound. -/
  u : S
  /-- Whether zero lies strictly between them. -/
  cross : C
  /-- The slope of the line. -/
  slope : S
  /-- The width of `relu(x) - slope x` over the bounds. -/
  gap : S

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

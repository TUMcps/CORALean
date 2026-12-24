module

public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# The window of a nonlinear ARX model and its maps

The state of the recursion of `generalOutputDynExpr`, as interval matrices.
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The state of the recursion after `t` steps: the window and its maps, of the first window (`A`),
of every input (`B`) and of the error of every step (`F`). -/
structure NonlinearARX.WindowMaps (𝕋 : Type) (q m p : ℕ) where
  W : Interval (Vec 𝕋 (p * q))
  A : Interval (Mat 𝕋 (p * q) (p * q))
  B : ℕ → Interval (Mat 𝕋 (p * q) m)
  F : ℕ → Interval (Mat 𝕋 (p * q) q)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# The curvature of one step of the zonotope reach

What the flow over a step of `LinearSys.verifyZonoStepFloat` adds to the linear combination of its
two ends, for a state `⟨c, G⟩` with `m` generators, in parts: a point of it is a value of the center
(`wc` plus `gu`), plus a value of the generators (`WG`) times the coefficients of the state, plus a
rest within `wr`. The steps `LinearSys.step_verifyCurvatureFloat` and
`LinearSys.step_verifySpeedCurvatureFloat` compute it in two ways.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- The curvature's parts, for `n` states and `m` generators. -/
structure LinearSys.VerifyZonoCurvature (𝕋 : Type) (n m : ℕ) where
  /-- The box of the center. -/
  wc : Interval (Mat 𝕋 n 1)
  /-- The box of the constant input's share, added to the center. -/
  gu : Interval (Mat 𝕋 n 1)
  /-- The box of the generators. -/
  WG : Interval (Mat 𝕋 n m)
  /-- The radius of the rest. -/
  wr : Vec 𝕋 n

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZono

@[expose] public section

/-!
# One step of the sound adaptive reach, as it is returned

`LinearSys.reachAdaptiveSoundFloat` places its steps on the grid `T j / 2^N`: a step starts at the
cell `start` and covers `width` cells, both exact naturals, so no time is ever rounded. It carries
its step size `Δt = T width / 2^N`, the budget its input generators were reduced with, the bounds of
the error it was accepted with, and its two output sets, over the step and at its end. A step inside
a stretch the caller skips has no sets.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A step over the cells `[start, start + width]`, its tuning and its sets in `q` outputs. -/
structure LinearSys.AdaptiveSoundStep (𝕋 : Type) (q : ℕ) where
  /-- The first cell of the step. -/
  start : ℕ
  /-- The number of cells it covers. -/
  width : ℕ
  /-- The step size. -/
  Δt : 𝕋
  /-- The 2-norm budget of the reduction of the input's generators. -/
  budget : 𝕋
  /-- The error of the set over the step (of the set at its end, for a skipped step). -/
  error : 𝕋
  /-- The error of the set at the end of the step. -/
  errorEnd : 𝕋
  /-- The output sets over the step and at its end; none for a skipped step. -/
  sets : Option (LinearSys.VerifyZono 𝕋 q × LinearSys.VerifyZono 𝕋 q)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

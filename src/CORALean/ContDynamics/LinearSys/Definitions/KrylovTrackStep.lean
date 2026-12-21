module

public import CORALean.ContSet.Interval.Float.Interval

@[expose] public section

/-!
# What one vector contributes to one step of the sound Krylov reach

A vector `v` of the initial set or a column of `B`, followed through its restart windows, on the
step `[jΔt, (j + 1)Δt]` of the grid: in a window `e^{tA} v = ν V ψ(τ) + e`, so with the rows
`P = ν C V` the outputs `C e^{tA} v` are `P ψ(τ) + C e`. The step holds the box of `P ŷ` at both
ends of the step (`start`, `stop`, `ŷ` the float iterate), the radii of `P (ψ - ŷ)` there
(`startErr`, `stopErr`), the box of the curvature `P Φ ψ` (`curv`) and the radii `|C_r| err` of
the window's error (`err`). `LinearSys.reachKrylovSoundFloat` computes them and builds the sets of
the step from them.
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- One vector on one step, its `p` outputs: the boxes of `P ŷ` at both ends with the radii of
the iterate's error, the box of the curvature, and the radii of the window's error. -/
structure LinearSys.KrylovTrackStep (𝕋 : Type) (p : ℕ) where
  /-- The box of `P ŷ` at the start of the step. -/
  start : Interval (Vec 𝕋 p)
  /-- The radii of `P (ψ - ŷ)` at the start of the step. -/
  startErr : Vec 𝕋 p
  /-- The box of `P ŷ` at the end of the step. -/
  stop : Interval (Vec 𝕋 p)
  /-- The radii of `P (ψ - ŷ)` at the end of the step. -/
  stopErr : Vec 𝕋 p
  /-- The box of the curvature `P Φ ψ` over the step. -/
  curv : Interval (Vec 𝕋 p)
  /-- The radii `|C_r| err` of the window's error. -/
  err : Vec 𝕋 p

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

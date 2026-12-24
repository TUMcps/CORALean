module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.ContDynamics.LinearSys.Definitions.VerifySupportOutcome

@[expose] public section

/-!
# What one pass of the support-function verification computed

The quantities of one step `k` of `LinearSys.verifySupportPassFloat`, for `r` halfspaces and `n`
states, and those of a whole pass: what a port compares its own values with. The outcome of a pass
keeps only the flags, so an error in a term that does not flip a flag is visible here alone.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- Step `k`: the rows and the sums after it, and what decides it. -/
structure LinearSys.VerifySupportStepData (𝕋 : Type) (r n : ℕ) where
  /-- The errors of the rows at `t_{k+1}`. -/
  errNext : Vec 𝕋 r
  /-- The curvature bound of the step. -/
  curv : Vec 𝕋 r
  /-- The support of `G u₀`, the constant input's part of the curvature. -/
  inputG : Vec 𝕋 r
  /-- The constant input's sum from above. -/
  cw : Vec 𝕋 r
  /-- The constant input's sum from below. -/
  cwd : Vec 𝕋 r
  /-- The varying input's outer sum. -/
  cov : Vec 𝕋 r
  /-- The varying input's inner sum. -/
  cin : Vec 𝕋 r
  /-- The rows `ℓ̃_{k+1}`. -/
  rowsNext : Mat 𝕋 r n
  /-- The accumulated errors of the rows at `t_{k+1}`. -/
  accNext : Vec 𝕋 r
  /-- The distances at `t_{k+1}` from above. -/
  up : Vec 𝕋 r
  /-- The distances at `t_{k+1}` from below. -/
  low : Vec 𝕋 r
  /-- Which halfspaces hold over the step. -/
  flag : Fin r → Bool

/-- The quantities of a pass that could run: the constants at its step size, the errors and the
distances at `t_0`, and the steps it made. -/
structure LinearSys.VerifySupportPassData (𝕋 : Type) (r n : ℕ) where
  /-- The radius of the ball of `e^{AΔt}`. -/
  rD : 𝕋
  /-- The factor of the growth bound. -/
  Y : 𝕋
  /-- The growth over a step. -/
  f : 𝕋
  /-- The bound of the curvature matrix. -/
  βF : 𝕋
  /-- The bound of the constant input's solution. -/
  βw : 𝕋
  /-- The bound of `G u₀`. -/
  βg : 𝕋
  /-- The bound of the varying input. -/
  βU : 𝕋
  /-- The errors of the rows at `t_0`. -/
  err₀ : Vec 𝕋 r
  /-- The distances at `t_0` from above. -/
  up₀ : Vec 𝕋 r
  /-- The steps made, in order: all of them, or those up to a falsification. -/
  steps : List (LinearSys.VerifySupportStepData 𝕋 r n)

/-- One pass: its step size, the number of steps asked for, its outcome, and its quantities where
it could run. -/
structure LinearSys.VerifySupportPassTrace (𝕋 : Type) (r n : ℕ) where
  /-- The step size. -/
  timeStep : 𝕋
  /-- The number of steps. -/
  nrSteps : ℕ
  /-- The outcome of the pass. -/
  outcome : LinearSys.VerifySupportOutcome r
  /-- The quantities, `none` where the step size was not converged or gave no bound. -/
  data : Option (LinearSys.VerifySupportPassData 𝕋 r n)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

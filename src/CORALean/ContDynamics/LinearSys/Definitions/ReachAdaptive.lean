module

public import CORALean.ContDynamics.LinearSys.Definitions.LinErrorBound

@[expose] public section

/-!
# The state of CORA's adaptive reachability algorithm for linear systems

What CORA.cpp's `priv_reach_adaptive` (CORA's `priv_reach_adaptive.m`, the tuning of [1, Alg. 2])
keeps besides its `LinErrorBound`: dense row-major matrices, zonotopes as a center and generator
rows, the cache of the Taylor quantities of `A` (`TaylorLinSys`: the powers of `A`, `A⁻¹`, per step
size `dt^i/i!`, `e^{A dt}` and the correction matrices), the save data of the step sizes used before
(shared by the runs of one verification) and the output sets of a run.

## References

* [1] [M. Wetzlinger, N. Kochdumper, S. Bak and M. Althoff. "Fully-Automated Verification of Linear
      Systems Using Inner- and Outer-Approximations of Reachable Sets". IEEE Transactions on
      Automatic Control,
      2023.](../../../../../references/2023/wetzlinger-fully-automated-verification.md)
-/

-- Authors:       Claude Opus 5.5
-- Written:       16-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- A dense matrix of `r` rows and `c` columns, row by row in `d`. -/
structure LinearSys.Dense (𝕋 : Type) where
  /-- The number of rows. -/
  r : ℕ
  /-- The number of columns. -/
  c : ℕ
  /-- The entries, row by row. -/
  d : Array 𝕋

/-- A zonotope: its center and its generators as the rows of a matrix. -/
structure LinearSys.RowZonotope (𝕋 : Type) where
  /-- The center. -/
  c : Array 𝕋
  /-- The generators, one per row. -/
  G : LinearSys.Dense 𝕋

/-- The cache entry of a step size `dt`: `dt^i/i!`, `e^{A dt}`, and the correction matrices `F`
and `G` as their lower and upper bounds. -/
structure LinearSys.TaylorStep (𝕋 : Type) where
  /-- The step size the entry was made for. -/
  dt : 𝕋
  /-- `dt^i/i!` for `i = 1, 2, ...`. -/
  dtoverfac : Array 𝕋
  /-- `e^{A dt}`, once known. -/
  eAdt : Option (LinearSys.Dense 𝕋)
  /-- The correction matrix of the state, once computed. -/
  F : Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)
  /-- The correction matrix of the input, once computed. -/
  G : Option (LinearSys.Dense 𝕋 × LinearSys.Dense 𝕋)

/-- CORA.cpp's `TaylorLinSys`: `A`, its powers `A^1, A^2, ...`, `A⁻¹` (`none` inside if `A` is
singular; the outer `none` until it is asked for) and the entries of the step sizes. -/
structure LinearSys.TaylorCache (𝕋 : Type) where
  /-- The system matrix. -/
  A : LinearSys.Dense 𝕋
  /-- The powers computed so far. -/
  powers : Array (LinearSys.Dense 𝕋)
  /-- The inverse, once asked for. -/
  inv : Option (Option (LinearSys.Dense 𝕋))
  /-- The entries of the step sizes, in the order they were made. -/
  steps : Array (LinearSys.TaylorStep 𝕋)

/-- The save data of a step size used before: whether its step was computed in full, the input's
curvature error and its sets, and the particular solution of the input. -/
structure LinearSys.AdaptiveSaved (𝕋 : Type) where
  /-- The step size. -/
  timeStep : 𝕋
  /-- Whether the step was computed in full. -/
  fullcomp : Bool
  /-- The curvature error of the input, NaN if not computed. -/
  eG : 𝕋
  /-- The center of the input's curvature set. -/
  GuC : Option (LinearSys.Dense 𝕋)
  /-- The box of the input's curvature set. -/
  GuG : Option (LinearSys.Dense 𝕋)
  /-- The particular solution of the constant input. -/
  Pu : Option (LinearSys.Dense 𝕋)
  /-- The first term of the particular solution of the input set. -/
  PUzero : Option (LinearSys.Dense 𝕋)
  /-- The later terms of the particular solution of the input set. -/
  PUinf : Option (LinearSys.Dense 𝕋)
  /-- The sum of the later terms' matrices. -/
  PUAsum : Option (LinearSys.Dense 𝕋)

/-- CORA.cpp's `AdaptiveSaveData`: one entry per step size used, and the share of the error for
the reduction once it is known. -/
structure LinearSys.AdaptiveSave (𝕋 : Type) where
  /-- The step sizes used. -/
  entries : Array (LinearSys.AdaptiveSaved 𝕋)
  /-- The share of the error for the reduction. -/
  redPerc : Option 𝕋

/-- The output sets of a run: per step the time-interval set and the time-point set with their
errors (`none` and NaN in a step that is not computed in full), the times, the step sizes, the
reduction budgets, and whether the bookkeeping was consistent. -/
structure LinearSys.AdaptiveResult (𝕋 : Type) where
  /-- The time-interval output sets. -/
  timeInterval : Array (Option (LinearSys.RowZonotope 𝕋))
  /-- Their errors. -/
  timeIntervalError : Array 𝕋
  /-- The time-point output sets, the first one of the initial set. -/
  timePoint : Array (Option (LinearSys.RowZonotope 𝕋))
  /-- Their errors. -/
  timePointError : Array 𝕋
  /-- The time points. -/
  time : Array 𝕋
  /-- The step sizes. -/
  timeStep : Array 𝕋
  /-- The bound of the reduction per step. -/
  budget : Array 𝕋
  /-- Whether the bookkeeping was consistent. -/
  internalOk : Bool

/-- What a run of CORA.cpp's `priv_reach_adaptive` is given: `A`, the input's generators `GU`
`(n, mU)` and constant offset `u` `(n, 1)`, the output matrix, the initial set and the horizon;
`e^{A dt}` per step size and the weights of the correction matrices (libm's values, inputs). -/
structure LinearSys.AdaptiveProblem (𝕋 : Type) where
  /-- The input's generators. -/
  GU : LinearSys.Dense 𝕋
  /-- The constant input. -/
  u : LinearSys.Dense 𝕋
  /-- The output matrix, if any. -/
  C : Option (LinearSys.Dense 𝕋)
  /-- The initial set. -/
  R0 : LinearSys.RowZonotope 𝕋
  /-- The horizon. -/
  tFinal : 𝕋
  /-- `e^{A dt}` per step size. -/
  expm : List (𝕋 × LinearSys.Dense 𝕋)
  /-- The weights `i^(-i/(i-1)) - i^(-1/(i-1))` from `i = 2` on. -/
  weights : Array 𝕋

/-- The trials of the running step, one entry per trial `kIter`, and the values of the chosen one:
the curvature boxes of the state and the input, and the particular solution of the input set. -/
structure LinearSys.AdaptiveTrials (𝕋 : Type) where
  /-- The center of the state's curvature box. -/
  boxFc : Array (Option (LinearSys.Dense 𝕋))
  /-- The radii of the state's curvature box. -/
  boxFg : Array (Option (LinearSys.Dense 𝕋))
  /-- The center of the input's curvature box. -/
  GuC : Array (Option (LinearSys.Dense 𝕋))
  /-- The radii of the input's curvature box. -/
  GuG : Array (Option (LinearSys.Dense 𝕋))
  /-- The first term of the particular solution of the input set. -/
  PUzero : Array (Option (LinearSys.Dense 𝕋))
  /-- Its later terms. -/
  PUinf : Array (Option (LinearSys.Dense 𝕋))
  /-- The sum of the later terms' matrices. -/
  PUAsum : Array (Option (LinearSys.Dense 𝕋))

/-- What a run of CORA.cpp's `priv_reach_adaptive` carries from step to step besides the cache,
the save data and the bookkeeping: the sets, the particular solutions, the time, the trials, the
errors and the output. -/
structure LinearSys.AdaptiveRun (𝕋 : Type) where
  /-- The times where a specification is unverified, united (none without verify). -/
  unsat : Array (𝕋 × 𝕋)
  /-- The horizon of the run. -/
  tFinal : 𝕋
  /-- The 2-norm of the output matrix, 1 without one. -/
  errR2y : 𝕋
  /-- The cache of the Taylor quantities. -/
  taylor : LinearSys.TaylorCache 𝕋
  /-- The save data. -/
  save : LinearSys.AdaptiveSave 𝕋
  /-- The error bookkeeping. -/
  errs : LinearSys.LinErrorBound 𝕋
  /-- The start set of the step. -/
  startset : LinearSys.RowZonotope 𝕋
  /-- The time-point set at the end of the step. -/
  Hstartp : LinearSys.RowZonotope 𝕋
  /-- The particular solution of the constant input over one step. -/
  Pu : LinearSys.Dense 𝕋
  /-- The particular solution of the constant input up to now. -/
  Putotal : LinearSys.Dense 𝕋
  /-- The boxed part of the particular solution of the input set. -/
  Ginf : LinearSys.Dense 𝕋
  /-- Its reducible generators, as columns. -/
  Gzero : Array (Array 𝕋)
  /-- Those generators without their largest entry. -/
  Ghat : Array (Array 𝕋)
  /-- Their girard metrics. -/
  girard : Array 𝕋
  /-- The time. -/
  t : 𝕋
  /-- The step size. -/
  timeStep : 𝕋
  /-- The step (the number of steps begun). -/
  k : ℕ
  /-- The trials of the running step. -/
  trials : LinearSys.AdaptiveTrials 𝕋
  /-- The errors of the time-interval sets. -/
  rcont : Array 𝕋
  /-- The errors of the time-point sets. -/
  rcontTp : Array 𝕋
  /-- The output. -/
  out : LinearSys.AdaptiveResult 𝕋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

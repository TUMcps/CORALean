module

public import CORALean.Global.Tensor

@[expose] public section

/-!
# CORA's `linErrorBound`: the error bookkeeping of the adaptive reachability algorithm

The bookkeeping of CORA's tuning of [1, Alg. 2], the reachability algorithm that tunes the step
size from an overall error bound: the properties of CORA's class `linErrorBound`
(`global/classes/linErrorBound.m`) as CORA.cpp's `LinErrorBound` (`priv_lin_error_bound.h`) holds
them. The error margin `emax` and the horizon `tFinal`; per step `k` and trial `kIter` the trial
step sizes, the committed errors and their bounds (lists of lists, grown as MATLAB grows an array
when an element is assigned); the running sums; the coefficients of the approximation functions;
and the brackets of the bisection of the step size. A NaN entry is a value that was not computed
(a step whose sets are not computed in full).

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

/-- One end of a bracket of the bisection: the step size, the error at it, the share of its bound
the error takes, and whether the error met the bound. -/
structure LinearSys.LinErrorBound.Bracket (𝕋 : Type) where
  /-- The step size. -/
  timeStep : 𝕋
  /-- The error at the step size. -/
  err : 𝕋
  /-- The share of the bound the error takes. -/
  perc : 𝕋
  /-- Whether the error met its bound. -/
  ok : Bool

/-- The properties of CORA's `linErrorBound`; the lists are indexed `[k]` or `[k][kIter]`. -/
structure LinearSys.LinErrorBound (𝕋 : Type) where
  /-- The full error margin. -/
  emax : 𝕋
  /-- The time horizon. -/
  tFinal : 𝕋
  /-- The trial step sizes. -/
  timeSteps : List (List 𝕋)
  /-- The committed accumulating error of a step. -/
  stepAcc : List (List 𝕋)
  /-- The committed reduction error of a step. -/
  stepRed : List 𝕋
  /-- The committed non-accumulating error of a step. -/
  seqNonacc : List (List 𝕋)
  /-- The accumulating error, summed over the steps. -/
  cumAcc : List 𝕋
  /-- The reduction error, summed over the steps. -/
  cumRed : List 𝕋
  /-- The bound of the accumulating error. -/
  boundAcc : List (List 𝕋)
  /-- The bound of the reduction error. -/
  boundRed : List (List 𝕋)
  /-- The reduction error at the horizon. -/
  boundRedMax : 𝕋
  /-- The bound of the remaining error. -/
  boundRem : List (List 𝕋)
  /-- The bound of the remaining accumulating error. -/
  boundRemacc : List 𝕋
  /-- Whether the accumulating error met its bound. -/
  boundAccOk : List (List Bool)
  /-- Whether the non-accumulating error met its bound. -/
  boundNonaccOk : List (List Bool)
  /-- The error of the particular solution (accumulating). -/
  idvPUtkplus1 : List (List 𝕋)
  /-- The curvature error of the state. -/
  idvF : List (List 𝕋)
  /-- The curvature error of the input. -/
  idvG : List (List 𝕋)
  /-- The error of the linear combination. -/
  idvLinComb : List (List 𝕋)
  /-- The error of the time dependency of the particular solution. -/
  idvPUtauk : List (List 𝕋)
  /-- Whether the approximation functions propose the step size (else the bisection). -/
  useApproxFun : Bool
  /-- The coefficients `a`, `b` of `ε(Δt) = a Δt² + b Δt` of the particular solution. -/
  coeffPUtkplus1 : 𝕋 × 𝕋
  /-- The coefficients of the curvature error of the state. -/
  coeffF : 𝕋 × 𝕋
  /-- The coefficients of the curvature error of the input. -/
  coeffG : 𝕋 × 𝕋
  /-- The coefficient `b` of the linear combination. -/
  coeffLinCombB : 𝕋
  /-- The coefficient `b` of the time dependency of the particular solution. -/
  coeffPUtaukB : 𝕋
  /-- The lower bracket of the accumulating error. -/
  lbAcc : LinearSys.LinErrorBound.Bracket 𝕋
  /-- The upper bracket of the accumulating error. -/
  ubAcc : LinearSys.LinErrorBound.Bracket 𝕋
  /-- The lower bracket of the non-accumulating error. -/
  lbNonacc : LinearSys.LinErrorBound.Bracket 𝕋
  /-- The upper bracket of the non-accumulating error. -/
  ubNonacc : LinearSys.LinErrorBound.Bracket 𝕋

/-- A call of a method of CORA's `linErrorBound`, with CORA.cpp's arguments. -/
inductive LinearSys.LinErrorBound.Event (𝕋 : Type) where
  /-- `nextBounds(Δt, t, k, kIter)`. -/
  | nextBounds (Δt t : 𝕋) (k kIter : ℕ)
  /-- `accumulateErrors(k, kIter)`. -/
  | accumulateErrors (k kIter : ℕ)
  /-- `removeRedundantValues(k, kIter)`. -/
  | removeRedundantValues (k kIter : ℕ)
  /-- `fullErrors(k)`. -/
  | fullErrors (k : ℕ)
  /-- `checkErrors(RoutError, RoutTpError)`. -/
  | checkErrors (RoutError RoutTpError : List 𝕋)
  /-- `computeErrorBoundReduction`, from `e^{A tFinal/100}` and the input generators `GU`. -/
  | computeErrorBoundReduction {n m : ℕ} (eAdt : Mat 𝕋 n n) (GU : Mat 𝕋 n m)
  /-- `updateCoefficientsApproxFun(k, kIter, fullcomp)`. -/
  | updateCoefficientsApproxFun (k kIter : ℕ) (fullcomp : Bool)
  /-- `updateBisection(k, kIter, isU, Δt)`. -/
  | updateBisection (k kIter : ℕ) (isU : Bool) (Δt : 𝕋)
  /-- `estimateTimeStepSize(t, k, kIter, fullcomp, Δt, maxΔt, isU)`. -/
  | estimateTimeStepSize (t : 𝕋) (k kIter : ℕ) (fullcomp : Bool) (Δt maxΔt : 𝕋) (isU : Bool)

/-- What a method returns besides the object. -/
inductive LinearSys.LinErrorBound.Output (𝕋 : Type) where
  /-- Nothing. -/
  | none
  /-- The errors of the time-interval and the time-point set (`fullErrors`). -/
  | errors (cont tp : 𝕋)
  /-- Whether the errors respect their bounds, and the bookkeeping is consistent (`checkErrors`). -/
  | checks (res internalOk : Bool)
  /-- The next trial step size (`estimateTimeStepSize`). -/
  | timeStep (Δt : 𝕋)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

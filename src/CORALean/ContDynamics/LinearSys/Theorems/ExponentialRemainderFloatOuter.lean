module

public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatSubset
public import CORALean.ContDynamics.LinearSys.Operations.ExponentialRemainderFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExponentialRemainderOuter
public import CORALean.ContDynamics.LinearSys.Theorems.ExpRemainderMatLeExpRemainderSquaringFloat
public import CORALean.ContDynamics.LinearSys.Theorems.HalvingsFloatSpec

@[expose] public section

/-!
# `MatExp.exponentialRemainder` holds the Taylor remainder, over a floating-point scalar

The exact layer's `exponentialRemainder_outer` at the real interval the stored one denotes: the
remainder of every member is within `e^N - Σ_{i ≤ η} Nⁱ/i!` of `0`, `N = abs(intMat)` read in ℝ.
`N` is the real image of the float `magnitudeMat`, nonnegative, so that bound is `E(1,η)` of `N`,
which `expRemainderSquaringFloat` bounds from above at the halvings found
(`expRemainderMat_le_expRemainderSquaringFloat`, admissible by `halvingsFloat_spec`); negation
is exact.

## Inputs
* `A` – float interval matrix
* `η` – Taylor order

## Hypotheses
* none

## Conclusion
* for the interval matrix returned, the Taylor remainder of every member lies in it
-/

-- Authors:       Claude Opus 5.5
-- Written:       19-November-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open CORALean FloatOps SoundFloatArithmetic NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.exponentialRemainder_outer (A : Interval (Mat 𝕋 n n)) (η : ℕ) :
    ∀ E ∈ MatExp.exponentialRemainder A η, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M - Real.MatExp.expTaylor M η ∈ E.toSet := by
  intro E hE M hM
  exact MatExp.exponentialRemainder_subset A η E hE
    (Real.MatExp.exponentialRemainder_outer A.nominal η (M := M) hM)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

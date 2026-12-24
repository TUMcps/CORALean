module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ParticularCoeff
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalInputTermFloat
public import CORALean.ContDynamics.LinearSys.Operations.IntegralSumNear
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter

@[expose] public section

/-!
# The exact sum of the integral terms lies in its interval

The sum of the exact terms `A^i Δt^(i+1) / (i+1)!` lies in the interval matrix of
`LinearSys.integralSumNear`, whatever the stored terms are.

## Inputs
* `sys` – linear system
* `Δt` – step size
* `T` – stored terms
* `η` – order

## Hypotheses
* `hΔt` – positive step size

## Conclusion
* exact sum in the interval matrix
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic ContSet ContSetLike Pointwise Matrix
open NormedSpace (exp)

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.sum_mem_integralSumNear (sys : LinearSys 𝕋 n) {Δt : 𝕋} (hΔt : 0 < toReal Δt)
    (T : ℕ → Mat 𝕋 n n) (η : ℕ) : -- --- CONCL ---
    ∑ i ∈ Finset.range (η + 1), Real.MatExp.particularCoeff (Scalar.toRealMat sys.A) (toReal Δt) i
      ∈ (sys.integralSumNear Δt T η).2.toSet := by -- --- PROOF ---
  induction η with
  | zero =>
    rw [Finset.sum_range_one]
    exact MatExp.smul_pow_mem_intervalInputTerm _ hΔt.le (Interval.mem_point sys.A) 0
  | succ i ih =>
    rw [Finset.sum_range_succ, LinearSys.integralSumNear]
    simp only [Interval.materialiseMat_eq]
    exact Interval.matPlus_outer _ _ ih
      (MatExp.smul_pow_mem_intervalInputTerm _ hΔt.le (Interval.mem_point sys.A) (i + 1))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

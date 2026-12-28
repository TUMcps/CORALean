module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSeriesFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# The continued series holds the terms of every matrix

With `M` in `A`, the power `N` in `P` and the partial sum `s` in `S`, the sum of `s` and the terms
`N M^j / (o + j)!` lies in the continued series.

## Inputs
* `A` – interval matrix
* `S` – partial sum
* `P` – power
* `o` – order of `P`
* `m` – number of terms
* `M` – matrix
* `N` – power of the matrix
* `s` – partial sum of the matrix

## Hypotheses
* `hM` – `M` lies in `A`
* `hN` – `N` lies in `P`
* `hs` – `s` lies in `S`

## Conclusion
* the continued sum lies in the continued series
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.mem_expIntervalSeries (A S P : Interval (Mat 𝕋 n n)) (o m : ℕ)
    {M N s : Mat ℝ n n} (hM : M ∈ A.toSet) (hN : N ∈ P.toSet)
    (hs : s ∈ S.toSet) : -- --- CONCL ---
    s + ∑ j ∈ Finset.range m, ((Nat.factorial (o + (j + 1)) : ℝ)⁻¹) • (N * M ^ (j + 1))
      ∈ (MatExp.expIntervalSeries A S P o m).toSet := by -- --- PROOF ---
  -- the powers
  have hpow : ∀ j, N * M ^ j ∈ (MatExp.powerFromInterval A P j).toSet := by
    intro j
    induction j with
    | zero => rw [pow_zero, mul_one]; exact hN
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ ih hM
  -- term by term
  induction m with
  | zero => simpa [MatExp.expIntervalSeries] using hs
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hf := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (o + (m + 1))
    exact Interval.matPlus_outer _ _ ih (Interval.smul_outer hf.1 hf.2 _ (hpow (m + 1)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.DependentTermsFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalMixedRestFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalSeriesFloatMem
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The split series with dependent terms of CORA.cpp encloses the exponential

The exponential is its series up to the order `k`, in the first part, plus the tail, in the second.

## Inputs
* `A` – interval matrix
* `k` – order of the split
* `η` – order of the series

## Hypotheses
* `hk` – the split is at order two at least, the order of the dependent terms
* `hkη` – and below the order of the series

## Conclusion
* the exponential of every matrix of `A` lies in the sum of the two parts
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open NormedSpace FloatOps SoundFloatArithmetic
open scoped Pointwise

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expIntervalMixed_outer (A : Interval (Mat 𝕋 n n)) {k η : ℕ}
    (hk : 2 ≤ k) (hkη : k < η) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalMixed A k η, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.1.toSet + E.2.toSet := by -- --- PROOF ---
  intro E hE M hM
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- the second-order terms at the step one
  obtain ⟨hsq, hH⟩ := MatExp.dependentTerms_outer A (one : 𝕋) hM
  rw [toReal_one, one_pow, one_smul] at hsq
  rw [toReal_one] at hH
  -- the power of the order past the split
  have hpow : ∀ j, M * M * M ^ j
      ∈ (MatExp.powerFromInterval A (MatExp.dependentTerms A one).intSq j).toSet := by
    intro j
    induction j with
    | zero => rw [pow_zero, mul_one]; exact hsq
    | succ j ih =>
      rw [pow_succ, ← mul_assoc]
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ ih hM
  have hterm : ∀ j, M * M * M ^ j = M ^ (2 + j) := fun j => by rw [← sq, ← pow_add]
  have hnext : M ^ (2 + d + 1) ∈ (Interval.matMul A (MatExp.powerFromInterval A
      (MatExp.dependentTerms A one).intSq (2 + d - 2))).toSet := by
    rw [show 2 + d - 2 = d by omega, pow_succ', ← hterm]
    exact Interval.matMul_outer _ _ hM (hpow d)
  have hrest := MatExp.mem_expIntervalMixedRest A _ hkη hM hnext R hR
  have hfirst := MatExp.mem_expIntervalSeries A _ _ 2 (2 + d - 2) hM hsq hH
  refine ⟨_, hfirst, _, hrest, ?_⟩
  -- the two add up to the exponential
  have e : 1 + Real.MatExp.expW M 1
      + ∑ j ∈ Finset.range (2 + d - 2),
          ((Nat.factorial (2 + (j + 1)) : ℝ)⁻¹) • (M * M * M ^ (j + 1))
      = Real.MatExp.expTaylor M (2 + d) := by
    have h3 : 2 + d + 1 = 3 + d := by omega
    rw [Real.MatExp.expTaylor, h3, Finset.sum_range_add, Nat.add_sub_cancel_left]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · simp [Finset.sum_range_succ, Real.MatExp.expW, sq, Nat.factorial]
      abel
    · rw [hterm, show 2 + (j + 1) = 3 + j by omega]
  dsimp only
  rw [e, add_sub_cancel]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

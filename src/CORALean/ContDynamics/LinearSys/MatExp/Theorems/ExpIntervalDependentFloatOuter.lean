module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalDependentFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.DependentTermsFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalSeriesFloatMem
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter

@[expose] public section

/-!
# CORA.cpp's dependent-terms exponential encloses the exponential

`I + M + M² / 2` lies in the second-order box (`dependentTerms_outer`), the higher terms in the
continued series and the rest in the remainder.

## Inputs
* `A` – interval matrix
* `η` – order of the series

## Hypotheses
* `hη` – the order is at least two, the order of the dependent terms

## Conclusion
* the exponential of every matrix of `A` lies in the result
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

theorem MatExp.expIntervalDependent_outer (A : Interval (Mat 𝕋 n n)) {η : ℕ}
    (hη : 2 ≤ η) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalDependent A η, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.toSet := by -- --- PROOF ---
  intro E hE M hM
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  -- the second-order terms at the step one
  obtain ⟨hsq, hH⟩ := MatExp.dependentTerms_outer A (one : 𝕋) hM
  rw [toReal_one, one_pow, one_smul] at hsq
  rw [toReal_one] at hH
  have h := Interval.matPlus_outer _ _
    (MatExp.mem_expIntervalSeries A _ _ 2 (η - 2) hM hsq hH)
    (MatExp.exponentialRemainder_outer A η R hR M hM)
  -- the three parts add up to the exponential
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hη
  have e : 1 + Real.MatExp.expW M 1
      + ∑ j ∈ Finset.range (2 + k - 2),
          ((Nat.factorial (2 + (j + 1)) : ℝ)⁻¹) • (M * M * M ^ (j + 1))
      = Real.MatExp.expTaylor M (2 + k) := by
    have hterm : ∀ j, M * M * M ^ (j + 1) = M ^ (3 + j) := fun j => by
      rw [← sq, ← pow_add]
      congr 1
      omega
    have h3 : 2 + k + 1 = 3 + k := by omega
    rw [Real.MatExp.expTaylor, h3, Finset.sum_range_add, Nat.add_sub_cancel_left]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · simp [Finset.sum_range_succ, Real.MatExp.expW, sq, Nat.factorial]
      abel
    · rw [hterm, show 2 + (j + 1) = 3 + j by omega]
  rw [e, add_sub_cancel] at h
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

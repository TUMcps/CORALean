module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalMixedRestFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalSeriesFloatMem
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter

@[expose] public section

/-!
# What is past the split of the series lies in the second part

With `M` in `A` and `M^(k+1)` in the power box, the exponential minus its series up to order `k`
lies in the second part.

## Inputs
* `A` – interval matrix
* `P` – power of order `k + 1`
* `k` – order of the split
* `η` – order of the series
* `M` – matrix

## Hypotheses
* `hkη` – the split is below the order
* `hM` – `M` lies in `A`
* `hP` – `M^(k+1)` lies in `P`

## Conclusion
* the tail of the series lies in the second part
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

theorem MatExp.mem_expIntervalMixedRest (A P : Interval (Mat 𝕋 n n)) {k η : ℕ} {M : Mat ℝ n n}
    (hkη : k < η) (hM : M ∈ A.toSet) (hP : M ^ (k + 1) ∈ P.toSet) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalMixedRest A P k η,
      exp M - Real.MatExp.expTaylor M k ∈ E.toSet := by -- --- PROOF ---
  intro E hE
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  have hf := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (k + 1)
  have h := Interval.matPlus_outer _ _
    (MatExp.mem_expIntervalSeries A _ _ (k + 1) (η - (k + 1)) hM hP
      (Interval.smul_outer hf.1 hf.2 _ hP))
    (MatExp.exponentialRemainder_outer A η R hR M hM)
  -- the two sums are the tail of the series up to `η`
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hkη)
  have e : ((Nat.factorial (k + 1) : ℝ)⁻¹) • M ^ (k + 1)
      + ∑ j ∈ Finset.range (k.succ + d - (k + 1)),
          ((Nat.factorial (k + 1 + (j + 1)) : ℝ)⁻¹) • (M ^ (k + 1) * M ^ (j + 1))
      = Real.MatExp.expTaylor M (k.succ + d) - Real.MatExp.expTaylor M k := by
    have h1 : k.succ + d + 1 = k + 1 + (d + 1) := by omega
    rw [Real.MatExp.expTaylor, Real.MatExp.expTaylor, h1, Finset.sum_range_add _ (k + 1),
      add_sub_cancel_left, Finset.sum_range_succ' _ d, add_comm,
      show k.succ + d - (k + 1) = d by omega]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (by simp)
    rw [← pow_add, show k + 1 + (j + 1) = k + 1 + (j + 1) from rfl]
  have e2 : ∀ a b c : Mat ℝ n n, a - c + (b - a) = b - c := fun a b c => by abel
  rw [e, e2] at h
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

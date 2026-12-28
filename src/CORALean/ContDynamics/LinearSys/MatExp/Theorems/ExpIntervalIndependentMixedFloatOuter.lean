module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalIndependentMixedFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalMixedRestFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalSeriesFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# The split independent series of CORA.cpp encloses the exponential

The exponential is its series up to the order `k`, in the first part, plus the tail, in the second.

## Inputs
* `A` – interval matrix
* `k` – order of the split
* `η` – order of the series

## Hypotheses
* `hk` – the split is at order one at least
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

theorem MatExp.expIntervalIndependentMixed_outer (A : Interval (Mat 𝕋 n n)) {k η : ℕ}
    (hk : 1 ≤ k) (hkη : k < η) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalIndependentMixed A k η, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.1.toSet + E.2.toSet := by -- --- PROOF ---
  intro E hE M hM
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- the power of the order past the split
  have hpow : ∀ j, M ^ (j + 1) ∈ (MatExp.powerFromInterval A A j).toSet := by
    intro j
    induction j with
    | zero => rw [zero_add, pow_one]; exact hM
    | succ j ih =>
      rw [pow_succ]
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ ih hM
  have hnext : M ^ (1 + d + 1) ∈ (Interval.matMul A (MatExp.powerFromInterval A A
      (1 + d - 1))).toSet := by
    rw [show 1 + d - 1 = d by omega, show 1 + d + 1 = d + 1 + 1 by omega, pow_succ']
    exact Interval.matMul_outer _ _ hM (hpow d)
  have hrest := MatExp.mem_expIntervalMixedRest A _ hkη hM hnext R hR
  -- the identity and the first order, then the further terms
  have hone : (1 : Mat ℝ n n) = toRealMat (diagonalBlock fun _ => (one : 𝕋)) := by
    funext i j
    simp [toRealMat, diagonalBlock, Matrix.one_apply, apply_ite toReal, toReal_one, toReal_zero]
  have hf := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) 1
  have hid : (1 : Mat ℝ n n) ∈ (Interval.point (diagonalBlock fun _ => (one : 𝕋))).toSet := by
    rw [hone]
    exact Interval.mem_point _
  have hstart := Interval.matPlus_outer _ _ hid
    (Interval.smul_outer hf.1 hf.2 _ hM)
  have hfirst := MatExp.mem_expIntervalSeries A _ _ 1 (1 + d - 1) hM hM hstart
  refine ⟨_, hfirst, _, hrest, ?_⟩
  -- the two add up to the exponential
  have e : (1 : Mat ℝ n n) + ((Nat.factorial 1 : ℝ)⁻¹) • M
      + ∑ j ∈ Finset.range (1 + d - 1),
          ((Nat.factorial (1 + (j + 1)) : ℝ)⁻¹) • (M * M ^ (j + 1))
      = Real.MatExp.expTaylor M (1 + d) := by
    have h2 : 1 + d + 1 = 2 + d := by omega
    rw [Real.MatExp.expTaylor, h2, Finset.sum_range_add, Nat.add_sub_cancel_left]
    refine congrArg₂ _ (by simp [Finset.sum_range_succ]) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← pow_succ', show j + 1 + 1 = 2 + j by omega, show 1 + (j + 1) = 2 + j by omega]
  dsimp only
  rw [e, add_sub_cancel]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

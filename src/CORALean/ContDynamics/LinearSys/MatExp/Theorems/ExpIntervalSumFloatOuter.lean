module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalSumFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.InvFactorialBoundsFloat
public import CORALean.ContDynamics.LinearSys.Theorems.ExponentialRemainderFloatOuter
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter

@[expose] public section

/-!
# CORA.cpp's interval matrix exponential encloses the exponential

For every matrix `M` of the box, each power of `M` lies in the box power (`matMul_outer`), the
partial sum in the partial sum of the boxes, and what is left in the remainder.

## Inputs
* `A` – interval matrix
* `η` – order of the series

## Hypotheses
* none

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


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The partial sum of a matrix's series lies in the partial sum of the boxes. -/
private theorem MatExp.aux_intervalPartialSum (A : Interval (Mat 𝕋 n n)) {M : Mat ℝ n n}
    (hM : M ∈ A.toSet) (k : ℕ) : -- --- CONCL ---
    Real.MatExp.expTaylor M k ∈ (MatExp.step_intervalPartialSum A k).toSet := by -- --- PROOF ---
  -- the powers first
  have hpow : ∀ j, M ^ (j + 1) ∈ (MatExp.step_powerRight A j).toSet := by
    intro j
    induction j with
    | zero => rw [zero_add, pow_one]; exact hM
    | succ j ih =>
      rw [pow_succ]
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ ih hM
  -- the identity, then term by term
  induction k with
  | zero =>
    have h : Real.MatExp.expTaylor M 0 = toRealMat (diagonalBlock fun _ => (one : 𝕋)) := by
      rw [Real.MatExp.expTaylor]
      funext i j
      simp [toRealMat, diagonalBlock, Matrix.one_apply, apply_ite toReal, toReal_one, toReal_zero]
    rw [h]
    exact Interval.mem_point _
  | succ k ih =>
    have h : Real.MatExp.expTaylor M (k + 1)
        = Real.MatExp.expTaylor M k + ((Nat.factorial (k + 1) : ℝ)⁻¹) • M ^ (k + 1) := by
      rw [Real.MatExp.expTaylor, Finset.sum_range_succ]
      rfl
    rw [h]
    have hf := MatExp.invFactorialBounds_mem (𝕋 := 𝕋) (k + 1)
    exact Interval.matPlus_outer _ _ ih (Interval.smul_outer hf.1 hf.2 _ (hpow k))


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expIntervalSum_outer (A : Interval (Mat 𝕋 n n)) (η : ℕ) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalSum A η, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.toSet := by -- --- PROOF ---
  intro E hE M hM
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hE
  have h := Interval.matPlus_outer _ _ (MatExp.aux_intervalPartialSum A hM η)
    (MatExp.exponentialRemainder_outer A η R hR M hM)
  rwa [add_sub_cancel] at h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

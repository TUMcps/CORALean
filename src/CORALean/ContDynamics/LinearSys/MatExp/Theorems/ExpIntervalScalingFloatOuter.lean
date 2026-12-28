module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntervalScalingFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalHornerFloatOuter
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpIntervalInvNatFloatMem
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ExpSeriesRemainderFloatBound
public import CORALean.ContSet.Interval.Float.Theorems.Basic
public import CORALean.ContSet.Interval.Float.Theorems.MatMulOuter
public import CORALean.ContSet.Interval.Float.Theorems.MatPlusOuter
public import CORALean.ContSet.Interval.Float.Theorems.MemPoint
public import CORALean.ContSet.Interval.Float.Theorems.SmulOuter
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# CORA.cpp's scaling and squaring encloses the exponential

`exp M = exp (M / 2^s) ^ (2^s)`: the scaled matrix lies in the scaled box, its exponential in the
Horner enclosure, and the power in the box power.

## Inputs
* `A` – interval matrix
* `N` – order of the Horner scheme
* `s` – scaling exponent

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


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.expIntervalScaling_outer (A : Interval (Mat 𝕋 n n)) (N s : ℕ) : -- --- CONCL ---
    ∀ E ∈ MatExp.expIntervalScaling A N s, ∀ M : Mat ℝ n n, M ∈ A.toSet →
      exp M ∈ E.toSet := by -- --- PROOF ---
  intro E hE M hM
  unfold MatExp.expIntervalScaling at hE
  split_ifs at hE with hp
  · exact absurd hE (by simp)
  obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.mp hE
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hp
  have hpos : 0 < toReal (nsmulDown (2 ^ s) (one : 𝕋)) := by
    have h := SoundFloatArithmetic.toReal_lt_of_ltStrict hp
    rwa [toReal_zero] at h
  set X : Mat ℝ n n := (((2 ^ s : ℕ)) : ℝ)⁻¹ • M with hX
  have hbox : X ∈ (MatExp.invNatSmul (2 ^ s) A).materialiseMat.toSet := by
    rw [Interval.materialiseMat_eq]
    exact MatExp.mem_invNatSmul _ A hpos hM
  have hexp := MatExp.expIntervalHorner_outer _ N H hH X hbox
  -- the powers of the enclosure
  have hpow : ∀ k, exp X ^ (k + 1) ∈ (MatExp.step_boxPower H k).toSet := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]; exact hexp
    | succ k ih =>
      rw [pow_succ']
      change _ ∈ (Interval.materialiseMat _).toSet
      rw [Interval.materialiseMat_eq]
      exact Interval.matMul_outer _ _ hexp ih
  have h := hpow (2 ^ s - 1)
  have h2 : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel Nat.one_le_two_pow
  have e : exp M = exp X ^ (2 ^ s) := by
    rw [← Matrix.exp_nsmul, hX, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [h2, ← e] at h
  exact h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import Mathlib.Analysis.Matrix.Normed
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ContinuousPeanoBakerInputTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.ContinuousPeanoBakerTerm
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntegralPowDivFactorialMul
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.PeanoBakerTermMulVec
public import CORALean.ContDynamics.LinearSys.MatExp.Theorems.IntervalIntegrableMulPeanoBakerTerm

@[expose] public section

/-!
# The Peano–Baker terms entry by entry

With `|A(s)| ≤ B` entrywise, the `k`-th term applied to `v` is at most `t^k/k! B^k |v|`, and the
`k`-th term of an input within `ν` at most `t^{k+1}/(k+1)! B^k ν`, entry by entry.

## Inputs
* `A` – time-varying matrix
* `B` – entrywise bound

## Hypotheses
* `hA` – matrix entries integrable
* `hAB` – matrix entries bounded

## Conclusion
* both entrywise bounds
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix MeasureTheory Filter NormedSpace Pointwise

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One order up: an integral of `A` times what is under `σ^m/m! c`. -/
private theorem aux_step {A : ℝ → Mat ℝ n n} {B : Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hAB : ∀ s i j, |A s i j| ≤ B i j) {f : ℝ → Vec ℝ n} {s : ℝ} (hs : 0 ≤ s)
    (hf : ContinuousOn f (Set.uIcc 0 s)) (m : ℕ) {c : Vec ℝ n}
    (hb : ∀ σ ∈ Set.Icc 0 s, ∀ j, |f σ j| ≤ σ ^ m / (Nat.factorial m : ℝ) * c j)
    (i : Fin n) : -- --- CONCL ---
    |(∫ σ in (0:ℝ)..s, A σ *ᵥ f σ) i|
      ≤ s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * (B *ᵥ c) i := by -- --- PROOF ---
  have hint := MatExp.intervalIntegrable_mulVec hA hf
  have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hcomp
  rw [← hcomp, ← MatExp.integral_pow_div_factorial_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hs (Eventually.of_forall fun σ hσ => ?_)
    ((by fun_prop : Continuous fun σ : ℝ =>
      σ ^ m / (Nat.factorial m : ℝ) * (B *ᵥ c) i).intervalIntegrable _ _)
  rw [Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_left_comm]
  exact mul_le_mul (hAB σ i j) (hb σ ⟨hσ.1.le, hσ.2⟩ j) (abs_nonneg _)
    ((abs_nonneg _).trans (hAB σ i j))


-- =======================================  MAIN THEOREM  ======================================= --

theorem MatExp.abs_peanoBakerTerm_mulVec_le {A : ℝ → Mat ℝ n n} {B : Mat ℝ n n}
    (hA : ∀ i j a b, IntervalIntegrable (fun s => A s i j) volume a b)
    (hAB : ∀ s i j, |A s i j| ≤ B i j) : -- --- CONCL ---
    (∀ (v : Vec ℝ n) (k : ℕ) (t : ℝ), 0 ≤ t → ∀ i, |(MatExp.peanoBakerTerm A k t *ᵥ v) i|
      ≤ t ^ k / (Nat.factorial k : ℝ) * ((B ^ k) *ᵥ fun j => |v j|) i) ∧
    ∀ {u : ℝ → Vec ℝ n}, (∀ a b, IntervalIntegrable u volume a b) → ∀ {ν : Vec ℝ n} {t : ℝ},
      (∀ s ∈ Set.Icc 0 t, ∀ j, |u s j| ≤ ν j) → ∀ (k : ℕ), ∀ s ∈ Set.Icc 0 t, ∀ i,
        |MatExp.peanoBakerInputTerm A u k s i|
          ≤ s ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) * ((B ^ k) *ᵥ ν) i := by -- --- PROOF ---
  constructor
  · intro v k
    induction k with
    | zero => intro t _ i; simp [MatExp.peanoBakerTerm]
    | succ k ih =>
      intro t ht i
      rw [(MatExp.peanoBakerTerm_mulVec hA _ _).2, pow_succ' B k, ← Matrix.mulVec_mulVec]
      exact aux_step hA hAB ht (MatExp.peanoBakerTerm_mulVec hA k v).1.continuousOn k
        (fun σ hσ j => ih σ hσ.1 j) i
  -- the input's terms, the same induction
  · intro u hu ν t hν k
    induction k with
    | zero =>
      intro s hs i
      show |(∫ σ in (0:ℝ)..s, u σ) i| ≤ _
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
        ).intervalIntegral_comp_comm (hu 0 s)
      simp only [ContinuousLinearMap.proj_apply] at hcomp
      rw [pow_zero, Matrix.one_mulVec, ← hcomp,
        ← MatExp.integral_pow_div_factorial_mul, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1
        (Eventually.of_forall fun σ hσ => ?_)
        ((by fun_prop : Continuous fun σ : ℝ =>
          σ ^ 0 / (Nat.factorial 0 : ℝ) * ν i).intervalIntegrable _ _)
      simpa using hν σ ⟨hσ.1.le, hσ.2.trans hs.2⟩ i
    | succ k ih =>
      -- one order up
      intro s hs i
      rw [MatExp.peanoBakerInputTerm, pow_succ' B k, ← Matrix.mulVec_mulVec]
      exact aux_step hA hAB hs.1 (MatExp.continuous_peanoBakerInputTerm hA hu k).continuousOn
        (k + 1) (fun σ hσ j => ih σ ⟨hσ.1, hσ.2.trans hs.2⟩ j) i

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

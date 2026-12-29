module

public import CORALean.ContDynamics.LinearSys.Definitions.NoiseCovariance
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The noise covariance from one matrix exponential

With `Q = C Cᵀ` the exponential of `t [-A Q; 0 Aᵀ]` is `[e^{-At}, e^{-At} Σ_s(t); 0, e^{Aᵀt}]`, so
that `Σ_s(t)` is the product of the transposed last block and the block above it (Van Loan's
method). Both sides solve `Φ' = [-A Q; 0 Aᵀ] Φ` from the identity.

## Inputs
* `A` – system matrix
* `C` – noise matrix
* `t` – time

## Hypotheses
* none

## Conclusion
* the blocks of the exponential
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n m : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- `Σ_s' = e^{At} C Cᵀ e^{Aᵀt}`. -/
private theorem aux_hasDerivAt_noise (A : Mat ℝ n n) (C : Mat ℝ n m) (t : ℝ) : -- --- CONCL ---
    HasDerivAt (noiseCovariance A C)
      (exp (t • A) * (C * C.transpose) * exp (t • A.transpose)) t := by -- --- PROOF ---
  set g : ℝ → Mat ℝ n n := fun u => exp (u • A) * (C * C.transpose) * exp (u • A.transpose)
    with hg
  have hcont : Continuous g :=
    ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp (continuous_id.smul continuous_const))
  -- the covariance is the integral of the matrix function `g`
  have hN : noiseCovariance A C = fun s => ∫ u in (0 : ℝ)..s, g u := by
    funext s
    ext i j
    have h1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := s)
      (fun u => g u i j) s
    have h2 : (∫ u in (0 : ℝ)..s, g u i j) = (∫ u in (0 : ℝ)..s, g u) i j :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
        : Mat ℝ n n →L[ℝ] ℝ).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ :=
          MeasureTheory.volume) 0 s)
    show (∫ τ in (0 : ℝ)..s, g (s - τ) i j) = _
    rw [h1, sub_self, sub_zero]
    exact h2
  rw [hN]
  haveI : TopologicalSpace.PseudoMetrizableSpace (Mat ℝ n n) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- `e^{-Ms} e^{Ms} = 1`. -/
private theorem aux_exp_neg_mul {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (s : ℝ) :
    exp (s • -M) * exp (s • M) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl M).neg_left.smul_left s).smul_right s)]
  simp


-- =======================================  MAIN THEOREM  ======================================= --

theorem exp_vanLoan (A : Mat ℝ n n) (C : Mat ℝ n m) (t : ℝ) : -- --- CONCL ---
    exp (t • fromBlocks (-A) (C * C.transpose) 0 A.transpose)
      = fromBlocks (exp (t • -A)) (exp (t • -A) * noiseCovariance A C t) 0
          (exp (t • A.transpose)) := by -- --- PROOF ---
  set M := fromBlocks (-A) (C * C.transpose) 0 A.transpose with hM
  set Φ : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fun s =>
    fromBlocks (exp (s • -A)) (exp (s • -A) * noiseCovariance A C s) 0 (exp (s • A.transpose))
    with hΦ
  -- the blocks as one linear map
  let L : (Mat ℝ n n × Mat ℝ n n × Mat ℝ n n) →ₗ[ℝ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    { toFun := fun P => fromBlocks P.1 P.2.1 0 P.2.2
      map_add' := fun P P' => by simp [fromBlocks_add]
      map_smul' := fun c P => by simp [fromBlocks_smul] }
  -- `Φ' = M Φ`
  have hΦd : ∀ s, HasDerivAt Φ (M * Φ s) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => exp (s • -A)) (-A * exp (s • -A)) s :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) s
    have h2 : HasDerivAt (fun s : ℝ => exp (s • A.transpose))
        (A.transpose * exp (s • A.transpose)) s := hasDerivAt_exp_smul_const' (𝕂 := ℝ) _ s
    have h3 := h1.mul (aux_hasDerivAt_noise A C s)
    have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk h1 (HasDerivAt.prodMk h3 h2))
    refine h.congr_deriv ?_
    show fromBlocks (-A * exp (s • -A)) (-A * exp (s • -A) * noiseCovariance A C s
        + exp (s • -A) * (exp (s • A) * (C * C.transpose) * exp (s • A.transpose))) 0
        (A.transpose * exp (s • A.transpose)) = M * Φ s
    rw [hM, hΦ, fromBlocks_multiply, ← Matrix.mul_assoc (exp (s • -A)),
      ← Matrix.mul_assoc (exp (s • -A)), aux_exp_neg_mul, Matrix.one_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
  -- `e^{-Ms} Φ(s)` does not change
  have hconst : ∀ s, HasDerivAt (fun s => exp (s • -M) * Φ s) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-M) s).mul (hΦd s)
    refine h.congr_deriv ?_
    show exp (s • -M) * -M * Φ s + exp (s • -M) * (M * Φ s) = 0
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, neg_add_cancel]
  have h0 : exp (t • -M) * Φ t = 1 := by
    have := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
      (fun s => (hconst s).deriv) t 0
    rw [this]
    have hN0 : noiseCovariance A C 0 = 0 := by
      ext i j
      simp [noiseCovariance]
    simp [hΦ, hN0, fromBlocks_one]
  have hinv : exp (t • M) * exp (t • -M) = 1 := by simpa using aux_exp_neg_mul (-M) t
  calc exp (t • M) = exp (t • M) * (exp (t • -M) * Φ t) := by rw [h0, Matrix.mul_one]
    _ = Φ t := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

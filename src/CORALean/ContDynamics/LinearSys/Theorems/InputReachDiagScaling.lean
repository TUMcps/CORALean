module

public import CORALean.ContDynamics.LinearSys.Operations.InputReach
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# The input-reachable set under a change of units

Writing the state as `x = S z` with an invertible diagonal `S` turns `ẋ = Ax + u` into
`ż = S⁻¹ A S z + S⁻¹ u`, and the input-reachable set of the second system is that of the first
read in the new units: nothing is lost or gained.

## Inputs
* `sys` – a system
* `sys'` – its scaled form
* `s` – the diagonal of `S`
* `U` – the input set
* `U'` – the scaled input set
* `τ` – time
* `y` – a point of the scaled state space

## Hypotheses
* `hs` – no entry of `s` is zero
* `hA` – `A' = S⁻¹ A S`
* `hU` – `v ∈ U'` if and only if `S v ∈ U`

## Conclusion
* `y ∈ P^R'(τ)` if and only if `S y ∈ P^R(τ)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSetLike Scalar NormedSpace MeasureTheory

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ} {𝕋 : Type} [Scalar 𝕋]
variable {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- One direction of the change of units. -/
private theorem aux_scaled_mem (sys sys' : LinearSys 𝕋 n) (s : Fin n → ℝ) (hs : ∀ i, s i ≠ 0)
    (hA : toRealMat sys'.A = diagonal (fun i => (s i)⁻¹) * toRealMat sys.A * diagonal s)
    (U U' : S n) (hU : ∀ v, v ∈ toSet U' → diagonal s *ᵥ v ∈ toSet U) (τ : ℝ) (y : Vec ℝ n)
    (hy : y ∈ sys'.inputReach U' τ) : -- --- CONCL ---
    (diagonal s *ᵥ y : Vec ℝ n) ∈ sys.inputReach U τ := by -- --- PROOF ---
  obtain ⟨u, hu, hmeas, rfl⟩ := hy
  -- `S` and its inverse
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal s with hD
  set Di : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (s i)⁻¹ with hDi
  have h₁ : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i))
  have h₂ : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hs i))
  let E : Vec ℝ n ≃L[ℝ] Vec ℝ n :=
    (Matrix.toLinearEquiv' D (invertibleOfRightInverse D Di h₁)).toContinuousLinearEquiv
  have hE : ∀ v : Vec ℝ n, E v = D *ᵥ v := fun v => rfl
  refine ⟨fun r => D *ᵥ u r, fun r hr => hU _ (hu r hr),
    E.continuous.comp_aestronglyMeasurable hmeas, ?_⟩
  -- `S` goes through the integral and through the exponential
  have hcomm : ∀ f : ℝ → Vec ℝ n, ∫ r in (0:ℝ)..τ, E (f r) = E (∫ r in (0:ℝ)..τ, f r) :=
    fun f => by simp only [intervalIntegral, E.integral_comp_comm, map_sub]
  rw [← hE, ← hcomm]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have hunit : IsUnit Di := IsUnit.of_mul_eq_one D h₂
  have hinv : Di⁻¹ = D := Matrix.inv_eq_right_inv h₂
  have hexp : exp ((τ - r) • toRealMat sys'.A) = Di * exp ((τ - r) • toRealMat sys.A) * D := by
    have h := Matrix.exp_conj Di ((τ - r) • toRealMat sys.A) hunit
    rw [hinv] at h
    rw [hA, ← h, Matrix.mul_smul, Matrix.smul_mul]
  show E (exp ((τ - r) • toRealMat sys'.A) *ᵥ u r) = exp ((τ - r) • toRealMat sys.A) *ᵥ (D *ᵥ u r)
  rw [hE, hexp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul,
    Matrix.mulVec_mulVec]


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSys.inputReach_diagScaling (sys sys' : LinearSys 𝕋 n) (s : Fin n → ℝ)
    (hs : ∀ i, s i ≠ 0)
    (hA : toRealMat sys'.A = diagonal (fun i => (s i)⁻¹) * toRealMat sys.A * diagonal s)
    (U U' : S n) (hU : ∀ v, v ∈ toSet U' ↔ diagonal s *ᵥ v ∈ toSet U) (τ : ℝ)
    (y : Vec ℝ n) : -- --- CONCL ---
    y ∈ sys'.inputReach U' τ ↔ (diagonal s *ᵥ y : Vec ℝ n) ∈ sys.inputReach U τ
      := by -- --- PROOF ---
  have h₁ : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hs i))
  have h₂ : diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hs i))
  refine ⟨aux_scaled_mem sys sys' s hs hA U U' (fun v => (hU v).1) τ y, fun hy => ?_⟩
  -- and back, by the inverse scaling
  have hback := aux_scaled_mem sys' sys (fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i))
    (by
      simp only [inv_inv]
      rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul, Matrix.mul_assoc, h₁,
        Matrix.mul_one])
    U' U (fun v hv => (hU _).2 (by rwa [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])) τ
    (diagonal s *ᵥ y) hy
  rwa [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec] at hback

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

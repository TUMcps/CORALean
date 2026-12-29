module

public import CORALean.ContDynamics.LinearSys.Krylov.Operations.ScaledSystemFloat
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# The scaled data of CORA.cpp's Krylov algorithms has the outputs of the original system

If the run returns, the returned data is `S⁻¹ A S`, `S⁻¹ v` and `C S` over the reals, with no
rounding error, so that `C' e^{t A'} v' = C e^{t A} v` for every start vector and time: every bound
on an output of the scaled system is a bound on that output of the original one. For the runs with
inputs see `LinearSys.IsTrajectory.diagScaling`.

## Inputs
* `A` – the state matrix
* `V` – the start vectors
* `C` – the output rows
* `e` – the exponents of `S`

## Hypotheses
* none

## Conclusion
* for the `A'`, `V'`, `C'` and diagonal of `S` of every returned value: `S` is invertible,
  `A' = S⁻¹ A S`, `C' = C S`, each row of `V'` is `S⁻¹` of that of `V`, and
  `C' e^{t A'} v' = C e^{t A} v` for every time `t`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A certified equality of products is one. -/
private theorem aux_sameProduct {a b c d : 𝕋} (h : Krylov.step_sameProduct a b c d = true) :
    toReal a * toReal b = toReal c * toReal d := by
  simp only [Krylov.step_sameProduct, Bool.and_eq_true] at h
  refine le_antisymm ?_ ?_
  · exact (mul_le_mulUp a b).trans ((toReal_le_of_le h.1).trans (mulDown_le_mul c d))
  · exact (mul_le_mulUp c d).trans ((toReal_le_of_le h.2).trans (mulDown_le_mul a b))

/-- The powers of two of the run are positive. -/
private theorem aux_powerOfTwo_pos (e : ℤ) : -- --- CONCL ---
    0 < toReal (Krylov.powerOfTwoFloat e : 𝕋) := by -- --- PROOF ---
  have half_pos : ∀ m : ℕ, 0 < toReal (half^[m] (one : 𝕋)) := fun m => by
    induction m with
    | zero => simp [toReal_one]
    | succ m ih =>
      rw [Function.iterate_succ_apply', toReal_half]
      positivity
  have double_pos : ∀ m : ℕ, 0 < toReal ((fun x => addUp x x)^[m] (one : 𝕋)) := fun m => by
    induction m with
    | zero => simp [toReal_one]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (add_pos ih ih).trans_le (add_le_addUp _ _)
  unfold Krylov.powerOfTwoFloat
  split
  · exact double_pos _
  · exact half_pos _


-- =======================================  MAIN THEOREM  ======================================= --

theorem Krylov.scaledSystemFloat_exact (A : Mat 𝕋 n n) (V : Mat 𝕋 k n) (C : Mat 𝕋 q n)
    (e : Fin n → ℤ) : -- --- CONCL ---
    ∀ r ∈ Krylov.scaledSystemFloat A V C e,
      (∀ i, 0 < toReal (r.2.2.2 i)) ∧
        toRealMat r.1 = diagonal (fun i => (toReal (r.2.2.2 i))⁻¹) * toRealMat A
          * diagonal (fun i => toReal (r.2.2.2 i)) ∧
        toRealMat r.2.2.1 = toRealMat C * diagonal (fun i => toReal (r.2.2.2 i)) ∧
        (∀ v, (fun j => toReal (r.2.1 v j))
          = diagonal (fun i => (toReal (r.2.2.2 i))⁻¹) *ᵥ fun j => toReal (V v j)) ∧
        ∀ (t : ℝ) (v : Fin k),
          toRealMat r.2.2.1 *ᵥ (exp (t • toRealMat r.1) *ᵥ fun j => toReal (r.2.1 v j))
            = toRealMat C *ᵥ (exp (t • toRealMat A) *ᵥ fun j => toReal (V v j))
      := by -- --- PROOF ---
  rintro ⟨A', V', C', s⟩ h
  -- the run returned: all the checks passed
  rw [Option.mem_def] at h
  unfold Krylov.scaledSystemFloat at h
  dsimp only at h
  split at h
  swap
  · simp at h
  rename_i hexact
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hexact
  obtain ⟨⟨hA, hV⟩, hC⟩ := hexact
  -- `S` and its inverse
  set σ : Fin n → ℝ := fun i => toReal (Krylov.powerOfTwoFloat (e i) : 𝕋) with hσ
  have hpos : ∀ i, 0 < σ i := fun i => aux_powerOfTwo_pos (e i)
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal σ with hD
  set Di : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (σ i)⁻¹ with hDi
  have h₁ : D * Di = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hpos i).ne')
  have h₂ : Di * D = 1 := by
    rw [hD, hDi, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hpos i).ne')
  -- the three matrices, from the certified products
  have eA : toRealMat (fun i j => mulUp (A i j) (Krylov.powerOfTwoFloat (e j - e i)))
      = Di * toRealMat A * D := by
    ext i j
    have h := aux_sameProduct (hA i j)
    rw [hD, hDi, mul_diagonal, diagonal_mul]
    simp only [toRealMat]
    rw [mul_assoc, ← show _ = toReal (A i j) * σ j from h]
    change _ = (σ i)⁻¹ * (_ * σ i)
    rw [mul_comm (toReal _) (σ i), inv_mul_cancel_left₀ (hpos i).ne']
  -- the rows: the factor on the right is one
  have eC : toRealMat (fun r j => mulUp (C r j) (Krylov.powerOfTwoFloat (e j)))
      = toRealMat C * D := by
    ext r j
    have h := aux_sameProduct (hC r j)
    rw [hD, mul_diagonal]
    simp only [toReal_one, mul_one] at h
    exact h
  have eV : ∀ v, (fun j => toReal (mulUp (V v j) (Krylov.powerOfTwoFloat (-(e j)))))
      = Di *ᵥ fun j => toReal (V v j) := fun v => by
    funext j
    have h := aux_sameProduct (hV v j)
    rw [toReal_one, mul_one] at h
    rw [hDi, mulVec_diagonal, ← h]
    change _ = (σ j)⁻¹ * (_ * σ j)
    rw [mul_comm (toReal _) (σ j), inv_mul_cancel_left₀ (hpos j).ne']
  refine ⟨hpos, eA, eC, eV, fun t v => ?_⟩
  -- `S⁻¹` goes through the exponential and cancels against `S`
  have hinv : Di⁻¹ = D := Matrix.inv_eq_right_inv h₂
  have hexp : ∀ M : Matrix (Fin n) (Fin n) ℝ, exp (t • (Di * M * D)) = Di * exp (t • M) * D := by
    intro M
    have h := Matrix.exp_conj Di (t • M) (IsUnit.of_mul_eq_one D h₂)
    rw [hinv] at h
    rw [← h, Matrix.mul_smul, Matrix.smul_mul]
  rw [eC, eA, eV v, hexp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc toRealMat C * D * (Di * exp (t • toRealMat A) * D) * Di
      = toRealMat C * (D * Di) * exp (t • toRealMat A) * (D * Di) := by
        simp only [Matrix.mul_assoc]
    _ = toRealMat C * exp (t • toRealMat A) := by rw [h₁, Matrix.mul_one, Matrix.mul_one]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

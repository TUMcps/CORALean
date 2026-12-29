module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.ExpIntegral
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# The exponential of `[A M; 0 0]` holds `e^{tA}` and the integral of `e^{sA} M`

The powers of `[A M; 0 0]` are `[Aᵏ, Aᵏ⁻¹M; 0 0]`, so the exponential series of `t[A M; 0 0]` is
`[e^{tA}, (∫₀ᵗ e^{sA} ds) M; 0 I]`: a constant input, appended to the state, is integrated exactly.

## Inputs
* `A` – system matrix
* `M` – the matrix of the constant terms
* `t` – time

## Hypotheses
* none

## Conclusion
* the exponential of the augmented matrix, block by block
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Real Matrix NormedSpace

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- The powers of the augmented matrix. -/
private theorem aux_pow (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin q) ℝ)
    (k : ℕ) : -- --- CONCL ---
    (fromBlocks A M 0 0) ^ (k + 1)
      = fromBlocks (A ^ (k + 1)) (A ^ k * M) (0 : Matrix (Fin q) (Fin n) ℝ) 0 := by -- --- PROOF ---
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, fromBlocks_multiply]
    simp [pow_succ', Matrix.mul_assoc]


/-- The series of the integral converges. -/
private theorem aux_summable (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : -- --- CONCL ---
    Summable fun i : ℕ =>
      (((Nat.factorial (i + 1) : ℝ))⁻¹ * t ^ (i + 1)) • A ^ i := by -- --- PROOF ---
  -- the terms are below those of the exponential series of `‖tA‖`, times `|t|`
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun i => (((Nat.factorial (i + 1) : ℝ))⁻¹ * t ^ (i + 1)) • A ^ i with hf
  change Summable f
  refine Summable.of_norm_bounded
    (g := fun i => |t| * (‖t • A‖ ^ i / Nat.factorial i)) ?_ fun i => ?_
  · exact (Real.summable_pow_div_factorial _).mul_left _
  -- each term: its norm, then the power and the factorial
  · have h1 : ‖f i‖ = (Nat.factorial (i + 1) : ℝ)⁻¹ * |t| ^ (i + 1) * ‖A ^ i‖ := by
      rw [hf]
      simp [norm_smul]
    have h2 : ‖A ^ i‖ ≤ ‖A‖ ^ i := by
      rcases i with _ | i
      · rw [pow_zero, pow_zero]
        rcases isEmpty_or_nonempty (Fin n) with h | h
        · simp [Subsingleton.elim (1 : Matrix (Fin n) (Fin n) ℝ) 0]
        · exact norm_one.le
      · exact norm_pow_le' _ i.succ_pos
    have h3 : (Nat.factorial (i + 1) : ℝ)⁻¹ ≤ (Nat.factorial i : ℝ)⁻¹ := by
      gcongr
      exact i.le_succ
    rw [h1, norm_smul, Real.norm_eq_abs, mul_pow]
    calc (Nat.factorial (i + 1) : ℝ)⁻¹ * |t| ^ (i + 1) * ‖A ^ i‖
        ≤ (Nat.factorial i : ℝ)⁻¹ * |t| ^ (i + 1) * ‖A‖ ^ i := by gcongr
      _ = |t| * (|t| ^ i * ‖A‖ ^ i / Nat.factorial i) := by ring


-- =======================================  MAIN THEOREM  ======================================= --

/-- The exponential of `t[A M; 0 0]`, block by block. -/
theorem Real.MatExp.exp_augmented (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin q) ℝ)
    (t : ℝ) : -- --- CONCL ---
    exp (t • fromBlocks A M 0 0)
      = fromBlocks (exp (t • A)) (MatExp.expIntegral A t * M)
          (0 : Matrix (Fin q) (Fin n) ℝ) 1 := by -- --- PROOF ---
  -- the series of the integral converges
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun i => (((Nat.factorial (i + 1) : ℝ))⁻¹ * t ^ (i + 1)) • A ^ i with hf
  have hsf : Summable f := aux_summable A t
  -- right multiplication by `M`, a continuous linear map
  let R : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin q) ℝ :=
    { toFun := fun X => X * M
      map_add' := fun a b => Matrix.add_mul a b M
      map_smul' := fun c a => Matrix.smul_mul c a M }
  -- the series of the exponential, without its first term
  have hN := expSeries_summable' (𝕂 := ℝ) (t • fromBlocks A M (0 : Matrix (Fin q) (Fin n) ℝ) 0)
  have hA := expSeries_summable' (𝕂 := ℝ) (t • A)
  have hterm : ∀ k : ℕ, ((Nat.factorial (k + 1) : ℝ))⁻¹
        • (t • fromBlocks A M (0 : Matrix (Fin q) (Fin n) ℝ) 0) ^ (k + 1)
      = fromBlocks (((Nat.factorial (k + 1) : ℝ))⁻¹ • (t • A) ^ (k + 1)) (f k * M) 0 0 := by
    intro k
    rw [smul_pow, aux_pow, smul_smul, fromBlocks_smul, smul_pow, smul_smul]
    simp [hf, Matrix.smul_mul]
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [show exp (t • A) = ∑' k : ℕ, ((Nat.factorial k : ℝ))⁻¹ • (t • A) ^ k from
    congrFun (exp_eq_tsum ℝ) _]
  erw [hN.tsum_eq_zero_add, hA.tsum_eq_zero_add]
  simp only [hterm, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  -- block by block
  have hsA := (summable_nat_add_iff 1).2 hA
  have hsM : Summable fun k => f k * M :=
    hsf.map (R) R.continuous_of_finiteDimensional
  -- the series of the blocks is the block of the series
  have hsum : (∑' k : ℕ, fromBlocks (((Nat.factorial (k + 1) : ℝ))⁻¹ • (t • A) ^ (k + 1))
        (f k * M) (0 : Matrix (Fin q) (Fin n) ℝ) 0)
      = fromBlocks (∑' k : ℕ, ((Nat.factorial (k + 1) : ℝ))⁻¹ • (t • A) ^ (k + 1))
          (∑' k, f k * M) 0 0 := by
    refine HasSum.tsum_eq ?_
    have h := (hsA.hasSum.prodMk hsM.hasSum)
    let L : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin q) ℝ) →ₗ[ℝ]
        Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ :=
      { toFun := fun p => fromBlocks p.1 p.2 0 0
        map_add' := fun a b => by simp [fromBlocks_add]
        map_smul' := fun c a => by simp [fromBlocks_smul] }
    exact h.map L (LinearMap.continuous_of_finiteDimensional L)
  have hI : (∑' k, f k * M) = MatExp.expIntegral A t * M :=
    (hsf.hasSum.map (R)
      (LinearMap.continuous_of_finiteDimensional _)).tsum_eq
  erw [hsum, hI, ← fromBlocks_one, fromBlocks_add]
  simp
  rfl

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

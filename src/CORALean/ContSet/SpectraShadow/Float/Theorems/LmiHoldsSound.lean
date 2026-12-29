module

public import CORALean.ContSet.SpectraShadow.Float.Operations.LmiHolds
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Variables that are found to solve the matrix inequality of a shadow do

## Inputs
* `S` – spectrahedral shadow
* `β` – its variables

## Hypotheses
* `h` – the answer is `true`

## Conclusion
* `A₀ + ∑ βₗ Aₗ` is positive semi-definite
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {α : Type}


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.lmiHolds_sound {S : SpectraShadow 𝕋 α} {β : Fin S.m → ℚ}
    (h : S.lmiHolds β = true) : -- --- CONCL ---
    (toRealMat S.A₀ + ∑ l, (β l : ℝ) • toRealMat (S.A l)).PosSemidef := by -- --- PROOF ---
  simp only [SpectraShadow.lmiHolds, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨hs, h⟩ := h
  -- the stored entries are those of the real matrix
  set M : Matrix (Fin S.k) (Fin S.k) ℚ := fun i j => ((Array.ofFn fun i => Array.ofFn fun j =>
    ToRat.toRat (S.A₀ i j) + ∑ l, β l * ToRat.toRat (S.A l i j)).getD i #[]).getD j 0 with hM
  have he : ∀ i j, (M i j : ℝ) = (toRealMat S.A₀ + ∑ l, (β l : ℝ) • toRealMat (S.A l)) i j :=
    fun i j => by
      have : M i j = ToRat.toRat (S.A₀ i j) + ∑ l, β l * ToRat.toRat (S.A l i j) := by simp [hM]
      rw [this]
      push_cast
      simp only [ToRat.toReal_toRat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, toRealMat]
  have hs : ∀ i j, M i j = M j i := hs
  have h : negativeDirection M = none := h
  clear_value M
  -- symmetric, and its form nonnegative
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, ← he, ← he, hs i j]
    simp
  · have := negativeDirection_eq_none hs h x
    refine this.trans_eq ?_
    simp only [he, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    simp

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

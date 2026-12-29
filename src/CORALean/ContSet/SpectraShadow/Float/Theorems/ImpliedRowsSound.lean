module

public import CORALean.ContSet.SpectraShadow.Float.Operations.ImpliedRows
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Rows that are found to follow from the matrix inequality of a shadow do

A positive semi-definite matrix has a nonnegative diagonal, and a zero there has zeros beside it.

## Inputs
* `S` – spectrahedral shadow
* `H` – rows in its variables
* `β` – its variables

## Hypotheses
* `h` – the answer is `true`
* `hβ` – the variables solve the inequality

## Conclusion
* they solve every row
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {α : Type}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An entry that a row stands for, at the variables `β`. -/
private theorem SpectraShadow.aux_entry {S : SpectraShadow 𝕋 α} {i j : Fin S.k} {row : Array 𝕋}
    {b : 𝕋} {s : ℚ} (h : S.step_isEntry i j row b s = true) (β : Fin S.m → ℝ) : -- --- CONCL ---
    (toRealMat S.A₀ + ∑ l, β l • toRealMat (S.A l)) i j =
      s * (toReal b - ∑ l : Fin S.m, toReal (row.getD l zero) * β l) := by -- --- PROOF ---
  simp only [SpectraShadow.step_isEntry, decide_eq_true_eq] at h
  have hb : (s : ℝ) * toReal b = toReal (S.A₀ i j) := by
    rw [← ToRat.toReal_toRat, ← ToRat.toReal_toRat]
    exact_mod_cast h.1
  have ha : ∀ l : Fin S.m, (s : ℝ) * toReal (row.getD l zero) = -toReal (S.A l i j) := fun l => by
    rw [← ToRat.toReal_toRat, ← ToRat.toReal_toRat]
    exact_mod_cast h.2 l
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toRealMat]
  rw [mul_sub, hb, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [← mul_assoc, ha l]
  ring

/-- A zero on the diagonal of a positive semi-definite matrix has zeros beside it. -/
private theorem SpectraShadow.aux_beside {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    {i j : Fin k} (hi : M i i = 0) : -- --- CONCL ---
    M i j = 0 := by -- --- PROOF ---
  by_cases hij : i = j
  · rw [← hij, hi]
  have hs : M j i = M i j := by simpa using hM.isHermitian.apply i j
  -- the form at `t eᵢ + eⱼ` is `2 t M i j + M j j`
  have key : ∀ t : ℝ, 0 ≤ 2 * t * M i j + M j j := fun t => by
    have := hM.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_single_one, single_one_dotProduct,
      Matrix.col_apply, hi, hs] at this
    linarith
  by_contra hne
  have h1 := key (-(M j j + 1) / (2 * M i j))
  have h2 : 2 * (-(M j j + 1) / (2 * M i j)) * M i j = -(M j j + 1) := by field_simp
  rw [h2] at h1
  linarith


-- =======================================  MAIN THEOREM  ======================================= --

theorem SpectraShadow.impliedRows_sound {S : SpectraShadow 𝕋 α} {H : HalfspaceRows 𝕋}
    (h : S.impliedRows H = true) {β : Fin S.m → ℝ}
    (hβ : (toRealMat S.A₀ + ∑ l, β l • toRealMat (S.A l)).PosSemidef) : -- --- CONCL ---
    H.n = S.m ∧
      (∀ r < H.b.size, ∑ l : Fin S.m, toReal ((H.A.getD r #[]).getD l zero) * β l ≤
        toReal (H.b.getD r zero)) ∧
      ∀ r < H.be.size, ∑ l : Fin S.m, toReal ((H.Ae.getD r #[]).getD l zero) * β l =
        toReal (H.be.getD r zero) := by -- --- PROOF ---
  simp only [SpectraShadow.impliedRows, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, List.mem_finRange, true_and, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hn, hA⟩, hE⟩ := h
  have hdiag := fun i => hβ.diag_nonneg (i := i)
  refine ⟨hn, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨i, hi⟩ := hA r hr
    have h1 := hdiag i
    rw [SpectraShadow.aux_entry hi β] at h1
    push_cast at h1
    linarith
  · obtain ⟨i, j, h⟩ := hE r hr
    rcases h with ⟨hz, he⟩ | ⟨hi, hj⟩
    -- beside a zero of the diagonal
    · have h0 : (toRealMat S.A₀ + ∑ l, β l • toRealMat (S.A l)) i i = 0 := by
        simp only [SpectraShadow.step_isZero, decide_eq_true_eq] at hz
        have hb : toReal (S.A₀ i i) = 0 := by rw [← ToRat.toReal_toRat, hz.1, Rat.cast_zero]
        have ha : ∀ l, toReal (S.A l i i) = 0 := fun l => by
          rw [← ToRat.toReal_toRat, hz.2 l, Rat.cast_zero]
        simp [Matrix.add_apply, Matrix.sum_apply, toRealMat, hb, ha]
      have h1 := SpectraShadow.aux_beside hβ (j := j) h0
      rw [SpectraShadow.aux_entry he β] at h1
      push_cast at h1
      linarith
    -- two opposite entries of the diagonal
    · have h1 := hdiag i
      have h2 := hdiag j
      rw [SpectraShadow.aux_entry hi β] at h1
      rw [SpectraShadow.aux_entry hj β] at h2
      push_cast at h1 h2
      linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

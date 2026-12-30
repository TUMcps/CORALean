module

public import CORALean.ContSet.Ellipsoid.Float.Operations.CheckRank
public import CORALean.ContSet.Ellipsoid.Float.Theorems.HoldsOffsetSound
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A rank that passes the check is the numerical rank

## Inputs
* `r` – the claimed radius
* `s` – the claimed value
* `t` – threshold
* `Q` – the shape matrix
* `V` – witness directions, one family
* `W` – witness directions, the other family

## Hypotheses
* `h` – the check passes

## Conclusion
* `r + s = n`, the form is above `t |x|²` on the image of `V`, at most `t |x|²` on that of `W`,
  and both maps are injective
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

private theorem Ellipsoid.aux_form {k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ)
    (c : Fin k → ℝ) : -- --- CONCL ---
    c ⬝ᵥ ((B.transpose * A * B).map (Rat.cast : ℚ → ℝ) *ᵥ c) =
      (B.map (Rat.cast : ℚ → ℝ) *ᵥ c) ⬝ᵥ
        (A.map (Rat.cast : ℚ → ℝ) *ᵥ (B.map (Rat.cast : ℚ → ℝ) *ᵥ c)) := by -- --- PROOF ---
  have : (B.transpose * A * B).map (Rat.cast : ℚ → ℝ) =
      (B.map (Rat.cast : ℚ → ℝ))ᵀ * A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
    have e := fun {a b d : ℕ} (M : Matrix (Fin a) (Fin b) ℚ) (N : Matrix (Fin b) (Fin d) ℚ) =>
      Matrix.map_mul (L := M) (M := N) (f := Rat.castHom ℝ)
    simp only [Rat.coe_castHom] at e
    rw [e, e, transpose_map]
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.checkRank_sound {r s : ℕ} {t : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {V : Matrix (Fin n) (Fin r) ℚ} {W : Matrix (Fin n) (Fin s) ℚ}
    (h : Ellipsoid.checkRank t Q V W = true) : -- --- CONCL ---
    r + s = n ∧
      (∀ c : Fin r → ℝ, c ≠ 0 →
        let x := V.map (Rat.cast : ℚ → ℝ) *ᵥ c
        x ≠ 0 ∧ (t : ℝ) * (x ⬝ᵥ x) < x ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ x)) ∧
      ∀ c : Fin s → ℝ, c ≠ 0 →
        let x := W.map (Rat.cast : ℚ → ℝ) *ᵥ c
        x ≠ 0 ∧ x ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ x) ≤ (t : ℝ) * (x ⬝ᵥ x) := by -- --- PROOF ---
  simp only [Ellipsoid.checkRank, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, -⟩, hV⟩, hVd⟩, hW⟩, hWd⟩ := h
  set A : Matrix (Fin n) (Fin n) ℚ := Q - Matrix.diagonal fun _ => t with hA
  -- the form of `Q - t I`
  have hAr : ∀ x : Fin n → ℝ, x ⬝ᵥ (A.map (Rat.cast : ℚ → ℝ) *ᵥ x) =
      x ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ x) - (t : ℝ) * (x ⬝ᵥ x) := by
    intro x
    have : A.map (Rat.cast : ℚ → ℝ) = Q.map (Rat.cast : ℚ → ℝ) - (t : ℝ) • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hA, hij]
    rw [this, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  -- a determinant that is not zero over ℚ makes the real matrix a unit
  have det_ne : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ), M.det ≠ 0 →
      IsUnit (M.map (Rat.cast : ℚ → ℝ)) := by
    intro k M hM
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have : (M.map (Rat.cast : ℚ → ℝ)).det = (M.det : ℝ) := (RingHom.map_det (Rat.castHom ℝ) M).symm
    rw [this]
    exact_mod_cast hM
  refine ⟨hn, fun c hc => ?_, fun c hc => ?_⟩
  -- above `t`: the form on the image of `V` is positive definite
  · have hpd : ((V.transpose * A * V).map (Rat.cast : ℚ → ℝ)).PosDef :=
      (Ellipsoid.holdsOffset_sound hV).1.posDef_iff_isUnit.mpr (det_ne _ hVd)
    have h1 := hpd.dotProduct_mulVec_pos hc
    rw [star_trivial, Ellipsoid.aux_form, hAr] at h1
    refine ⟨fun h0 => ?_, by linarith⟩
    rw [h0] at h1
    simp at h1
  -- at most `t`: `W` is injective, then the sign of its form
  · have hx : W.map (Rat.cast : ℚ → ℝ) *ᵥ c ≠ 0 := by
      intro h0
      refine hc (mulVec_injective_of_isUnit (det_ne _ hWd) ?_)
      have : (W.transpose * W).map (Rat.cast : ℚ → ℝ) =
          (W.map (Rat.cast : ℚ → ℝ))ᵀ * W.map (Rat.cast : ℚ → ℝ) := by
        have e := Matrix.map_mul (L := W.transpose) (M := W) (f := Rat.castHom ℝ)
        simp only [Rat.coe_castHom] at e
        rw [e, transpose_map]
      rw [this, ← mulVec_mulVec, h0, mulVec_zero, mulVec_zero]
    refine ⟨hx, ?_⟩
    have h1 := (Ellipsoid.holdsOffset_sound hW).1.dotProduct_mulVec_nonneg c
    have h2 : (-(W.transpose * A * W)).map (Rat.cast : ℚ → ℝ) =
        -((W.transpose * A * W).map (Rat.cast : ℚ → ℝ)) := by
      ext i j
      simp
    rw [star_trivial, h2, neg_mulVec, dotProduct_neg, Ellipsoid.aux_form, hAr] at h1
    linarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

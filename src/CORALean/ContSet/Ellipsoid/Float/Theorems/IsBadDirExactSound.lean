module

public import CORALean.ContSet.Ellipsoid.Float.Operations.IsBadDirExact
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A direction that is found bad for the difference of two ellipsoids is

CORA's condition with the largest generalized eigenvalue replaced by any upper bound `λ` of the
quotients `vᵀQ₂v / vᵀQ₁v`, of which it is the least, and multiplied by `√(lᵀQ₂l)`.

## Inputs
* `tol` – tolerance
* `Q₁` – the shape matrix of the first
* `Q₂` – the shape matrix of the second
* `l` – the direction
* `lam` – a bound of the quotients

## Hypotheses
* `h₁` – `Q₁` is positive semi-definite, as the constructor of an ellipsoid checks up to rounding
* `h` – the answer is `true`
* `hlam` – `lam` bounds the quotients

## Conclusion
* CORA's condition holds: `√(lᵀQ₁l) > (1 / λ + tol) √(lᵀQ₂l)`
-/

-- Authors:       Claude Opus 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A rational form at a rational vector, over the reals. -/
private theorem Ellipsoid.aux_value_cast (M : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    ((Ellipsoid.formQ M y : ℚ) : ℝ) = (fun i => (y i : ℝ)) ⬝ᵥ
      (M.map (Rat.cast : ℚ → ℝ) *ᵥ fun i => (y i : ℝ)) := by
  simp only [Ellipsoid.formQ, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Rat.cast_sum,
    Rat.cast_mul, mul_assoc]

/-- The rational square root rounded down is a lower bound. -/
private theorem Ellipsoid.aux_sqrtDown_le {q : ℚ} (hq : 0 ≤ q) : -- --- CONCL ---
    ((Ellipsoid.step_sqrtDown q : ℚ) : ℝ) ≤ √(q : ℝ) := by -- --- PROOF ---
  refine Real.le_sqrt_of_sq_le ?_
  -- over the rationals, times `4⁸⁰`
  have h1 : ((Nat.sqrt ⌊q * 4 ^ 80⌋.toNat : ℚ)) ^ 2 ≤ q * 4 ^ 80 := by
    have hs : Nat.sqrt ⌊q * 4 ^ 80⌋.toNat ^ 2 ≤ ⌊q * 4 ^ 80⌋.toNat := Nat.sqrt_le' _
    have hf : ((⌊q * 4 ^ 80⌋.toNat : ℤ) : ℚ) ≤ q * 4 ^ 80 := by
      rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
      exact Int.floor_le _
    refine le_trans ?_ hf
    exact_mod_cast hs
  have h2 : Ellipsoid.step_sqrtDown q ^ 2 ≤ q := by
    rw [Ellipsoid.step_sqrtDown, div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ q * 4 ^ 80 := h1
      _ = q * (2 ^ 80) ^ 2 := by norm_num
  exact_mod_cast h2


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.isBadDirExact_sound {tol : ℚ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} {l : Fin n → ℚ}
    (h₁ : ((Ellipsoid.shapeQ 0 Q₁).map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h : Ellipsoid.isBadDirExact tol Q₁ Q₂ l = true) {lam : ℝ}
    (hlam : ∀ v : Fin n → ℝ, v ⬝ᵥ ((Ellipsoid.shapeQ 0 Q₂).map (Rat.cast : ℚ → ℝ) *ᵥ v) ≤
      lam * (v ⬝ᵥ ((Ellipsoid.shapeQ 0 Q₁).map (Rat.cast : ℚ → ℝ) *ᵥ v))) : -- --- CONCL ---
    (1 / lam + tol) * √((fun i => (l i : ℝ)) ⬝ᵥ ((Ellipsoid.shapeQ 0 Q₂).map (Rat.cast : ℚ → ℝ) *ᵥ
        fun i => (l i : ℝ))) <
      √((fun i => (l i : ℝ)) ⬝ᵥ ((Ellipsoid.shapeQ 0 Q₁).map (Rat.cast : ℚ → ℝ) *ᵥ
        fun i => (l i : ℝ))) := by -- --- PROOF ---
  simp only [← Ellipsoid.aux_value_cast]
  simp only [Ellipsoid.isBadDirExact] at h
  generalize Ellipsoid.shapeQ 0 Q₁ = Q₁ at *
  generalize Ellipsoid.shapeQ 0 Q₂ = Q₂ at *
  set a := Ellipsoid.formQ Q₁ l
  set b := Ellipsoid.formQ Q₂ l
  split_ifs at h with hb
  -- no extent of the second
  · have hb' : √(b : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast hb)
    rw [hb', mul_zero]
    exact Real.sqrt_pos.mpr (by exact_mod_cast of_decide_eq_true h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hm⟩, h⟩ := h
  have hb : 0 < b := not_le.mp hb
  split at h
  swap
  · simp at h
  rename_i v _
  have hv : Ellipsoid.formQ Q₁ v / (Ellipsoid.step_sqrtDown (a / b) - tol) < Ellipsoid.formQ Q₂ v :=
    of_decide_eq_true h
  set m := Ellipsoid.step_sqrtDown (a / b) - tol with hmdef
  -- the direction `v` shows `1 / m < lam`
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hv' : ((Ellipsoid.formQ Q₁ v : ℚ) : ℝ) / m < (Ellipsoid.formQ Q₂ v : ℚ) := by
    exact_mod_cast hv
  have hl := hlam fun i => (v i : ℝ)
  simp only [← Ellipsoid.aux_value_cast] at hl
  have n₁ : (0 : ℝ) ≤ (Ellipsoid.formQ Q₁ v : ℚ) := by
    rw [Ellipsoid.aux_value_cast]
    simpa using h₁.dotProduct_mulVec_nonneg fun i => (v i : ℝ)
  have hlt := hv'.trans_le hl
  have hpos : (0 : ℝ) < (Ellipsoid.formQ Q₁ v : ℚ) := by
    refine lt_of_le_of_ne n₁ fun h0 => ?_
    rw [← h0] at hlt
    simp at hlt
  have hinv : 1 / (m : ℝ) < lam := by
    rw [div_eq_mul_one_div, mul_comm] at hlt
    exact lt_of_mul_lt_mul_right hlt n₁
  have hmlam : 1 / lam < m := by
    rw [div_lt_comm₀ (lt_trans (by positivity) hinv) hM]
    exact hinv
  -- the ratio is above `m + tol`
  have hr : (m : ℝ) + tol ≤ √((a / b : ℚ) : ℝ) := by
    have := Ellipsoid.aux_sqrtDown_le (div_nonneg ha hb.le)
    rw [hmdef]
    push_cast
    push_cast at this
    linarith
  have hB : (0 : ℝ) < √(b : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hb)
  have : √((a / b : ℚ) : ℝ) = √(a : ℝ) / √(b : ℝ) := by
    push_cast
    exact Real.sqrt_div (by exact_mod_cast ha) _
  rw [this, le_div_iff₀ hB] at hr
  refine lt_of_lt_of_le ?_ hr
  exact mul_lt_mul_of_pos_right (by linarith) hB

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

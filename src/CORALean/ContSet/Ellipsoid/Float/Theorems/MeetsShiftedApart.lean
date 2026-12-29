module

public import CORALean.ContSet.Ellipsoid.Float.Operations.MeetsShifted
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Two ellipsoids that are found apart are disjoint

A common point `x` has `yᵀ d = yᵀ (x - q) - yᵀ (x - q - d) ≤ √(yᵀQ₁y) + √(yᵀQ₂y)`, whose square is
at most `yᵀQ₁y / p + yᵀQ₂y / (1 - p) = yᵀ d`; but `yᵀ d` is above one.

## Inputs
* `tol` – how far above one the weighted measure must be
* `Q₁` – the shape matrix of the first
* `Q₂` – the shape matrix of the second
* `d` – the center of the second less that of the first
* `q` – the center of the first

## Hypotheses
* `tol_nonneg` – the tolerance is not negative
* `h₁` – `Q₁` is positive semi-definite, as the constructor of an ellipsoid checks up to rounding
* `h₂` – so is `Q₂`
* `h` – the answer is `false`

## Conclusion
* the ellipsoids have no point in common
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
private theorem Ellipsoid.aux_formQ_cast (M : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) :
    ((Ellipsoid.formQ M y : ℚ) : ℝ) = (fun i => (y i : ℝ)) ⬝ᵥ
      (M.map (Rat.cast : ℚ → ℝ) *ᵥ fun i => (y i : ℝ)) := by
  simp only [Ellipsoid.formQ, dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Rat.cast_sum,
    Rat.cast_mul, mul_assoc]

/-- A vector `y` that the search takes for a separation is one. -/
private theorem Ellipsoid.aux_apart {tol p : ℚ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} {d y : Fin n → ℚ}
    (tol_nonneg : 0 ≤ tol) (h₁ : (Q₁.map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h₂ : (Q₂.map (Rat.cast : ℚ → ℝ)).PosSemidef) (q : Fin n → ℝ) (hp : 0 < p) (hp' : p < 1)
    (h : 1 + tol < ∑ i, d i * y i) (hv : ∑ i, d i * y i =
      Ellipsoid.formQ Q₁ y / p + Ellipsoid.formQ Q₂ y / (1 - p)) : -- --- CONCL ---
    Disjoint (Real.Ellipsoid.ofShape (Q₁.map (Rat.cast : ℚ → ℝ)) q).toSet
      (Real.Ellipsoid.ofShape (Q₂.map (Rat.cast : ℚ → ℝ))
        fun i => q i + d i).toSet := by -- --- PROOF ---
  rw [Real.Ellipsoid.ofShape_eq h₁, Real.Ellipsoid.ofShape_eq h₂]
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  have a₁ := (Real.Ellipsoid.mem_toSet_iff_dot _ _).mp hx fun i => (y i : ℝ)
  have a₂ := (Real.Ellipsoid.mem_toSet_iff_dot _ _).mp hx' fun i => (y i : ℝ)
  simp only [← Ellipsoid.aux_formQ_cast] at a₁ a₂
  -- the forms and the value as reals
  have n₁ : (0 : ℝ) ≤ (Ellipsoid.formQ Q₁ y : ℚ) := by
    rw [Ellipsoid.aux_formQ_cast]
    simpa using h₁.dotProduct_mulVec_nonneg fun i => (y i : ℝ)
  have n₂ : (0 : ℝ) ≤ (Ellipsoid.formQ Q₂ y : ℚ) := by
    rw [Ellipsoid.aux_formQ_cast]
    simpa using h₂.dotProduct_mulVec_nonneg fun i => (y i : ℝ)
  -- named: the extents of both along `y`, squared, and the value
  set a : ℝ := ((Ellipsoid.formQ Q₁ y : ℚ) : ℝ)
  set b : ℝ := ((Ellipsoid.formQ Q₂ y : ℚ) : ℝ)
  set v : ℝ := ((∑ i, d i * y i : ℚ) : ℝ) with hvdef
  have hv1 : 1 < v := by
    have : (1 : ℚ) < ∑ i, d i * y i := by linarith
    rw [hvdef]
    exact_mod_cast this
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  have hP' : (0 : ℝ) < 1 - p := by
    have : (p : ℝ) < 1 := by exact_mod_cast hp'
    linarith
  have hve : v = a / p + b / (1 - p) := by
    rw [hvdef, hv]
    push_cast
    rfl
  -- how far a common point is from both centers along `y`
  have hle : v ≤ √a + √b := by
    have : v = ((fun i => (y i : ℝ)) ⬝ᵥ (x - q)) -
        (fun i => (y i : ℝ)) ⬝ᵥ (x - fun i => q i + (d i : ℝ)) := by
      rw [hvdef, ← dotProduct_sub]
      push_cast
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith [(abs_le.mp a₁).2, (abs_le.mp a₂).1]
  -- the weighted mean of the squares
  have hsq : (√a + √b) ^ 2 ≤ v := by
    have h2 : v - (√a + √b) ^ 2 = ((1 - p) * √a - p * √b) ^ 2 / (p * (1 - p)) := by
      rw [hve]
      nth_rewrite 1 [← Real.sq_sqrt n₁, ← Real.sq_sqrt n₂]
      field_simp
      ring
    have : 0 ≤ ((1 - p) * √a - p * √b) ^ 2 / (p * (1 - p)) := by positivity
    linarith
  nlinarith

/-- The search answers `false` only at such a vector. -/
private theorem Ellipsoid.aux_weigh {tol : ℚ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (tol_nonneg : 0 ≤ tol) (h₁ : (Q₁.map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h₂ : (Q₂.map (Rat.cast : ℚ → ℝ)).PosSemidef) (q : Fin n → ℝ) (k : ℕ) {lo hi : ℚ}
    (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1)
    (h : Ellipsoid.step_weigh tol Q₁ Q₂ d k lo hi = false) : -- --- CONCL ---
    Disjoint (Real.Ellipsoid.ofShape (Q₁.map (Rat.cast : ℚ → ℝ)) q).toSet
      (Real.Ellipsoid.ofShape (Q₂.map (Rat.cast : ℚ → ℝ))
        fun i => q i + d i).toSet := by -- --- PROOF ---
  induction k generalizing lo hi with
  | zero => simp [Ellipsoid.step_weigh] at h
  | succ k ih =>
    unfold Ellipsoid.step_weigh at h
    simp only at h
    split at h
    · simp at h
    · split_ifs at h with hv
      · exact Ellipsoid.aux_apart tol_nonneg h₁ h₂ q (by linarith) (by linarith) hv.1 hv.2
      -- the search goes on in one of the halves
      · exact ih (by linarith) (by linarith) hhi h
      · exact ih hlo (by linarith) (by linarith) h


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.meetsShifted_apart {tol : ℚ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (tol_nonneg : 0 ≤ tol) (h₁ : ((Ellipsoid.shapeQ 0 Q₁).map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h₂ : ((Ellipsoid.shapeQ 0 Q₂).map (Rat.cast : ℚ → ℝ)).PosSemidef) (q : Fin n → ℝ)
    (h : Ellipsoid.meetsShifted tol Q₁ Q₂ d = false) :
    Disjoint (Real.Ellipsoid.ofShape ((Ellipsoid.shapeQ 0 Q₁).map (Rat.cast : ℚ → ℝ)) q).toSet
      (Real.Ellipsoid.ofShape ((Ellipsoid.shapeQ 0 Q₂).map (Rat.cast : ℚ → ℝ))
        fun i => q i + d i).toSet :=
  Ellipsoid.aux_weigh tol_nonneg h₁ h₂ q 60 le_rfl one_pos le_rfl h

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

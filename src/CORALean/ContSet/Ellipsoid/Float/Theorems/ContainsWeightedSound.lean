module

public import CORALean.ContSet.Ellipsoid.Float.Operations.ContainsWeighted
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import CORALean.ContSet.Ellipsoid.Real.Theorems.MemToSetIffDot
public import CORALean.ContSet.Ellipsoid.Real.Theorems.OfShapeEq
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# A zonotope that weights prove inside an ellipsoid is inside

By the Cauchy-Schwarz inequality `(∑ |lᵀ gⱼ|)² ≤ ∑ wⱼ · ∑ (lᵀ gⱼ)² / wⱼ` in every direction `l`. At
tolerance zero the grown shape matrix is `Q` (`Ellipsoid.shapeQ_zero`).

## Inputs
* `tol` – tolerance
* `Q` – the shape matrix of the ellipsoid
* `gs` – the offset of the zonotope's center and its generators, each with its weight
* `q` – the center of the ellipsoid
* `x` – factors

## Hypotheses
* `h` – the answer is `true`
* `hx` – the factors are at most one in magnitude, that of the offset is one

## Conclusion
* the point of the zonotope with these factors lies in the ellipsoid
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

/-- The Cauchy-Schwarz inequality with the factors at most one. -/
private theorem Ellipsoid.aux_cauchy {m : ℕ} {w x a : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (hsum : ∑ k, w k ≤ 1) (hx : ∀ k, |x k| ≤ 1) : -- --- CONCL ---
    (∑ k, x k * a k) ^ 2 ≤ ∑ k, a k ^ 2 / w k := by -- --- PROOF ---
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun k => x k * a k) (f := w) (g := fun k => (x k * a k) ^ 2 / w k)
    (fun k _ => (hw k).le) (fun k _ => div_nonneg (sq_nonneg _) (hw k).le)
    fun k _ => (mul_div_cancel₀ _ (hw k).ne').ge
  refine hcs.trans (le_trans (mul_le_of_le_one_left ?_ hsum) ?_)
  · exact Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hw k).le
  refine Finset.sum_le_sum fun k _ => (div_le_div_iff_of_pos_right (hw k)).mpr ?_
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (hx k))

/-- The form less the weighted squares of the generators is that of the difference. -/
private theorem Ellipsoid.aux_split (W : Matrix (Fin n) (Fin n) ℚ) (gs : List ((Fin n → ℚ) × ℚ))
    (l : Fin n → ℝ) : -- --- CONCL ---
    ∑ i, ∑ j, l i * ((W i j -
      ∑ k : Fin gs.length, gs[k].1 i * gs[k].1 j / gs[k].2 : ℚ) : ℝ) * l j =
      l ⬝ᵥ (W.map (Rat.cast : ℚ → ℝ) *ᵥ l) -
        ∑ k : Fin gs.length, (l ⬝ᵥ fun i => (gs[k].1 i : ℝ)) ^ 2 / gs[k].2 := by -- --- PROOF ---
  have hk : ∀ k : Fin gs.length, (l ⬝ᵥ fun i => (gs[k].1 i : ℝ)) ^ 2 / gs[k].2 =
      ∑ i, ∑ j, l i * (gs[k].1 i : ℝ) * (l j * (gs[k].1 j : ℝ)) / gs[k].2 := fun k => by
    rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_div _ _ _
  simp only [hk]
  -- the sum over the generators inside
  have hin : ∑ k : Fin gs.length, ∑ i, ∑ j,
      l i * (gs[k].1 i : ℝ) * (l j * (gs[k].1 j : ℝ)) / gs[k].2 = ∑ i, ∑ j,
        ∑ k : Fin gs.length, l i * (gs[k].1 i : ℝ) * (l j * (gs[k].1 j : ℝ)) / gs[k].2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hin]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ => by ring)


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.containsWeighted_sound {tol : ℚ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {gs : List ((Fin n → ℚ) × ℚ)} (h : Ellipsoid.containsWeighted tol Q gs = true)
    (q : Fin n → ℝ) {x : Fin gs.length → ℝ} (hx : ∀ k, |x k| ≤ 1) : -- --- CONCL ---
    (fun i => q i + ∑ k, x k * (gs[k].1 i : ℝ)) ∈
      (Real.Ellipsoid.ofShape ((Ellipsoid.shapeQ tol Q).map (Rat.cast : ℚ → ℝ))
        q).toSet := by -- --- PROOF ---
  simp only [Ellipsoid.containsWeighted, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨hs, hw⟩, hsum⟩, h⟩ := h
  set W := Ellipsoid.shapeQ tol Q
  have hw : ∀ k : Fin gs.length, (0 : ℝ) < gs[k].2 := fun k => by exact_mod_cast hw k
  have hsum : ∑ k : Fin gs.length, (gs[k].2 : ℝ) ≤ 1 := by exact_mod_cast hsum
  -- the squares of the generators along `l`, each by its weight, are at most the form
  have key : ∀ l : Fin n → ℝ, ∑ k : Fin gs.length, (l ⬝ᵥ fun i => (gs[k].1 i : ℝ)) ^ 2 / gs[k].2 ≤
      l ⬝ᵥ (W.map (Rat.cast : ℚ → ℝ) *ᵥ l) := fun l => by
    have := negativeDirection_eq_none
      (fun i j => by
        simp only [hs i j]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)) h l
    have he := Ellipsoid.aux_split W gs l
    linarith [he ▸ this]
  have hQ : (W.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun l => ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, hs i j]
    · simpa using (Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hw k).le).trans (key l)
  rw [Real.Ellipsoid.ofShape_eq hQ, Real.Ellipsoid.mem_toSet_iff_dot]
  intro l
  -- the point along `l`
  have he : l ⬝ᵥ ((fun i => q i + ∑ k, x k * (gs[k].1 i : ℝ)) - q) =
      ∑ k, x k * (l ⬝ᵥ fun i => (gs[k].1 i : ℝ)) := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, add_sub_cancel_left]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  show |l ⬝ᵥ (_ - q)| ≤ _
  rw [he]
  refine Real.abs_le_sqrt (le_trans ?_ (key l))
  exact Ellipsoid.aux_cauchy hw hsum hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

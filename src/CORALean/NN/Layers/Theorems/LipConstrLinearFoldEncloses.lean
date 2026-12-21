module

public import CORALean.NN.Layers.Theorems.Basic
public import CORALean.NN.Layers.Operations.LipConstrLinearFold
public import CORALean.NN.Layers.Operations.LipConstrScale
public import CORALean.NN.Layers.Theorems.LinearFoldedEncloses

@[expose] public section

/-!
# `Layer.lipConstrLinearFold` encloses the Lipschitz-constrained layer

The exact divisor `max(1, λ⁻¹ Σⱼ |Wᵢⱼ|)` lies between the two rounded ones, both at least `1`, so
each `Nᵢ Wᵢⱼ` and `Nᵢ bᵢ` lies between the quotients by them.

## Inputs
* `W` – weight matrix
* `b` – bias
* `lam` – Lipschitz bound

## Hypotheses
* `hl` – `λ > 0`

## Conclusion
* the layer encloses `x ↦ N (W x + b)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike Plus Mtimes Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]
  [Float.AddError S 𝕋] {n m k c : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Layer.lipConstrLinearFold_encloses (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (lam : 𝕋)
    (hl : 0 < toReal lam) : -- --- CONCL ---
    (Layer.lipConstrLinearFold (S := S) W b lam).Encloses fun x i =>
      Layer.lipConstrScale (toRealMat W) (toReal lam) i
        * (toRealMat W *ᵥ x + toRealVec b) i := by -- --- PROOF ---
  set N := Layer.lipConstrScale (toRealMat W) (toReal lam) with hN
  set lower : Vec 𝕋 m := fun i =>
    maximum (divDown (sumDown fun j => absolute (W i j)) lam) one with hlower
  set norm : Vec 𝕋 m := fun i =>
    maximum (divUp (sumUp fun j => absolute (W i j)) lam) one with hnorm
  -- `N_i a` lies between the quotients of `a` by the two divisors
  have hbr : ∀ i (a : 𝕋), toReal (minimum (divDown a (lower i)) (divDown a (norm i)))
        ≤ N i * toReal a
      ∧ N i * toReal a ≤ toReal (maximum (divUp a (lower i)) (divUp a (norm i))) := by
    intro i a
    set D : ℝ := max 1 ((toReal lam)⁻¹ * ∑ j, |toReal (W i j)|) with hD
    have hNi : N i * toReal a = toReal a / D := by
      show (1 / D) * toReal a = toReal a / D
      ring
    -- the row sum and the divisor, between their roundings
    have hdn : toReal (sumDown fun j => absolute (W i j)) ≤ ∑ j, |toReal (W i j)| :=
      le_trans (sumDown_le_sum _) (le_of_eq (Finset.sum_congr rfl fun j _ => toReal_absolute _))
    have hup : ∑ j, |toReal (W i j)| ≤ toReal (sumUp fun j => absolute (W i j)) :=
      sum_abs_le_radius (d := W) i
    have hlo : toReal (lower i) ≤ D := by
      simp only [hlower, toReal_maximum, toReal_one, hD, max_comm (1 : ℝ)]
      refine max_le_max (le_trans (divDown_le_div _ _ hl) ?_) le_rfl
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hdn hl.le
    have hhi : D ≤ toReal (norm i) := by
      simp only [hnorm, toReal_maximum, toReal_one, hD, max_comm (1 : ℝ)]
      refine max_le_max (le_trans ?_ (div_le_divUp _ _ hl)) le_rfl
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hup hl.le
    have h1 : 0 < toReal (lower i) := by
      simp only [hlower, toReal_maximum, toReal_one]
      exact lt_of_lt_of_le one_pos (le_max_right _ _)
    have hDpos : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : 0 < toReal (norm i) := lt_of_lt_of_le hDpos hhi
    -- dividing by the larger divisor shrinks a nonnegative numerator, a negative one grows
    rw [toReal_minimum, toReal_maximum, hNi]
    rcases le_total 0 (toReal a) with ha | ha
    · exact ⟨le_trans (min_le_right _ _) (le_trans (divDown_le_div _ _ h2)
          (div_le_div_of_nonneg_left ha hDpos hhi)),
        le_trans (le_trans (div_le_div_of_nonneg_left ha h1 hlo) (div_le_divUp _ _ h1))
          (le_max_left _ _)⟩
    · have key : ∀ {u v : ℝ}, 0 < u → u ≤ v → toReal a / u ≤ toReal a / v := by
        intro u v hu huv
        have := div_le_div_of_nonneg_left (neg_nonneg.2 ha) hu huv
        rw [neg_div, neg_div] at this
        exact neg_le_neg_iff.1 this
      exact ⟨le_trans (min_le_left _ _) (le_trans (divDown_le_div _ _ h1) (key h1 hlo)),
        le_trans (le_trans (key hDpos hhi) (div_le_divUp _ _ h2)) (le_max_right _ _)⟩
  -- the generic enclosure at these boxes
  have h := Layer.linearFolded_encloses (S := S)
    (fun i j => divUp (W i j) (norm i)) (fun i => divUp (b i) (norm i))
    ⟨fun i j => minimum (divDown (W i j) (lower i)) (divDown (W i j) (norm i)),
      fun i j => maximum (divUp (W i j) (lower i)) (divUp (W i j) (norm i))⟩
    ⟨fun i => minimum (divDown (b i) (lower i)) (divDown (b i) (norm i)),
      fun i => maximum (divUp (b i) (lower i)) (divUp (b i) (norm i))⟩
    (Matrix.diagonal N * toRealMat W) (fun i => N i * toRealVec b i)
    (fun i j => by
      rw [Matrix.diagonal_mul]
      exact hbr i (W i j))
    (fun i => hbr i (b i))
  refine h.congr fun x => funext fun i => ?_
  simp only [Pi.add_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_add]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

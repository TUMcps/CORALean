module

public import CORALean.ContSet.HPolytope.Float.Operations.CheckDistance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A distance that passes the check is the distance to the polytope

## Inputs
* `tol` – tolerance
* `d` – the claimed distance
* `A` – halfspace normals
* `b` – halfspace offsets
* `μ` – the multipliers
* `p` – the point or offset
* `x` – a point

## Hypotheses
* `h` – the check passes

## Conclusion
* `x` satisfies the constraints up to `tol` and is at the distance `d` of `p`, and no point of the
  polytope is nearer than `d`, both in the square up to `tol (1 + d²)`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem HPolytope.checkDistance_sound {tol d : ℚ} {A : Matrix (Fin m) (Fin n) ℚ} {b μ : Fin m → ℚ}
    {p x : Fin n → ℚ} (h : HPolytope.checkDistance tol A b p d x μ = true) : -- --- CONCL ---
    (∀ i, (A *ᵥ x) i ≤ b i + tol) ∧ |d ^ 2 - (p - x) ⬝ᵥ (p - x)| ≤ tol * (1 + d ^ 2) ∧
      ∀ z : Fin n → ℝ, (∀ i, (A.map (Rat.cast : ℚ → ℝ) *ᵥ z) i ≤ (b i : ℝ)) →
        (d : ℝ) ^ 2 - tol * (1 + (d : ℝ) ^ 2) ≤
          ((fun i => (p i : ℝ)) - z) ⬝ᵥ ((fun i => (p i : ℝ)) - z) := by -- --- PROOF ---
  simp only [HPolytope.checkDistance, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, hx⟩, hμ⟩, hd⟩, hlow⟩ := h
  refine ⟨hx, hd, fun z hz => ?_⟩
  set pr : Fin n → ℝ := fun i => (p i : ℝ) with hpr
  set w := pr - z with hw
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have cast : (d : ℝ) ^ 2 - tol * (1 + (d : ℝ) ^ 2) = ((d ^ 2 - tol * (1 + d ^ 2) : ℚ) : ℝ) := by
    push_cast
    rfl
  -- a distance within the tolerance of zero needs no multipliers
  rw [cast]
  rcases hlow with h0 | ⟨⟨hu, hgap⟩, hsq⟩
  · exact le_trans (by exact_mod_cast h0) hww
  set u : Fin n → ℚ := A.transpose *ᵥ μ with hud
  set ur : Fin n → ℝ := fun i => (u i : ℝ) with hur
  have hur2 : ur = (A.map (Rat.cast : ℚ → ℝ))ᵀ *ᵥ fun i => (μ i : ℝ) := by
    funext i
    have := RingHom.map_mulVec (Rat.castHom ℝ) A.transpose μ i
    simpa [hur, hud, Function.comp_def, ← transpose_map] using this
  have huz : ur ⬝ᵥ z ≤ ((μ ⬝ᵥ b : ℚ) : ℝ) := by
    rw [hur2, mulVec_transpose, ← dotProduct_mulVec]
    simp only [dotProduct, Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) ?_
    exact_mod_cast hμ i
  have hup : ur ⬝ᵥ pr = ((u ⬝ᵥ p : ℚ) : ℝ) := by
    simp [dotProduct, hur, hpr]
  have huu : ur ⬝ᵥ ur = ((u ⬝ᵥ u : ℚ) : ℝ) := by
    simp [dotProduct, hur]
  have hgapr : (0 : ℝ) ≤ ((u ⬝ᵥ p - μ ⬝ᵥ b : ℚ) : ℝ) := by exact_mod_cast hgap
  -- the gap is below `uᵀ (p - z)`, and Cauchy-Schwarz bounds that
  have h1 : ((u ⬝ᵥ p - μ ⬝ᵥ b : ℚ) : ℝ) ≤ ur ⬝ᵥ w := by
    rw [hw, dotProduct_sub, hup, Rat.cast_sub]
    linarith
  have h2 : (ur ⬝ᵥ w) ^ 2 ≤ (ur ⬝ᵥ ur) * (w ⬝ᵥ w) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ur w
    simpa only [dotProduct, pow_two] using this
  have hu0 : (0 : ℝ) < ((u ⬝ᵥ u : ℚ) : ℝ) := by
    have h0 : 0 ≤ ur ⬝ᵥ ur := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [huu] at h0
    exact lt_of_le_of_ne h0 (by exact_mod_cast hu.symm)
  refine le_of_mul_le_mul_left ?_ hu0
  have h3 : ((u ⬝ᵥ u : ℚ) : ℝ) * ((d ^ 2 - tol * (1 + d ^ 2) : ℚ) : ℝ) ≤
      ((u ⬝ᵥ p - μ ⬝ᵥ b : ℚ) : ℝ) ^ 2 := by
    rw [mul_comm]
    exact_mod_cast hsq
  refine h3.trans ((pow_le_pow_left₀ hgapr h1 2).trans (h2.trans_eq ?_))
  rw [huu]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContSet.Ellipsoid.Float.Operations.HoldsShifted
public import CORALean.Global.LinProg.Certify.Theorems.NegativeDirectionEqNone
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An ellipsoid that another is found to hold is held

With `a = lᵀ d` and `b = lᵀ S l ≥ 0` the found `p` gives `(|a| + √b)² ≤ a² / (1 - p) + b / p`, the
form of a matrix that is at most `Q`.

## Inputs
* `Q` – the shape matrix of the outer ellipsoid
* `d` – the center of the inner one less that of the outer one
* `S` – the shape matrix of the inner one

## Hypotheses
* `hS` – `S` is positive semi-definite, as the constructor of an ellipsoid checks up to rounding
* `h` – the answer is `true`

## Conclusion
* `Q` is positive semi-definite and every direction has `|lᵀ d| + √(lᵀ S l) ≤ √(lᵀ Q l)`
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

/-- The weighted mean of two squares bounds the square of the sum. -/
private theorem Ellipsoid.aux_mean {a b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p)
    (hp' : p < 1) : -- --- CONCL ---
    (|a| + √b) ^ 2 ≤ a ^ 2 / (1 - p) + b / p := by -- --- PROOF ---
  have h1 : 0 < 1 - p := by linarith
  have h2 : a ^ 2 / (1 - p) + b / p - (|a| + √b) ^ 2 =
      (p * |a| - (1 - p) * √b) ^ 2 / (p * (1 - p)) := by
    have : b = √b ^ 2 := (Real.sq_sqrt hb).symm
    rw [← sq_abs a, this, Real.sqrt_sq (Real.sqrt_nonneg b)]
    field_simp
    ring
  have : 0 ≤ (p * |a| - (1 - p) * √b) ^ 2 / (p * (1 - p)) := by positivity
  linarith

/-- The search finds a `p` in `(0, 1)` whose matrix is at most `Q`. -/
private theorem Ellipsoid.aux_found {Q S : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ} (k : ℕ)
    {lo hi : ℚ} (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1)
    (h : Ellipsoid.step_search Q S d k lo hi = true) : -- --- CONCL ---
    ∃ p : ℚ, 0 < p ∧ p < 1 ∧
      negativeDirection (fun i j => Q i j - d i * d j / (1 - p) - S i j / p) =
        none := by -- --- PROOF ---
  induction k generalizing lo hi with
  | zero => simp [Ellipsoid.step_search] at h
  | succ k ih =>
    unfold Ellipsoid.step_search at h
    simp only at h
    split at h
    · exact ⟨(lo + hi) / 2, by linarith, by linarith, by assumption⟩
    -- the search goes on in one of the halves
    · split_ifs at h
      · exact ih hlo (by linarith) (by linarith) h
      · exact ih (by linarith) (by linarith) hhi h


-- =======================================  MAIN THEOREM  ======================================= --

theorem Ellipsoid.holdsShifted_sound {Q : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    {S : Matrix (Fin n) (Fin n) ℚ}
    (hS : (S.map (Rat.cast : ℚ → ℝ)).PosSemidef)
    (h : Ellipsoid.holdsShifted Q d S = true) : -- --- CONCL ---
    (Q.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧ ∀ l : Fin n → ℝ,
      |l ⬝ᵥ fun i => (d i : ℝ)| + √(l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l)) ≤
        √(l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l)) := by -- --- PROOF ---
  simp only [Ellipsoid.holdsShifted, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hsymm, h⟩ := h
  have hq : ∀ i j, Q i j = Q j i := fun i j => (hsymm i j).1
  have hs : ∀ i j, S i j = S j i := fun i j => (hsymm i j).2
  have hSl : ∀ l : Fin n → ℝ, 0 ≤ l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l) := fun l => by
    simpa using hS.dotProduct_mulVec_nonneg l
  -- the square of the claim, in both cases
  have key : ∀ l : Fin n → ℝ,
      (|l ⬝ᵥ fun i => (d i : ℝ)| + √(l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l))) ^ 2 ≤
        l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) := fun l => by
    split_ifs at h with hd
    · have := negativeDirection_eq_none (fun i j => by simp only [hq i j, hs i j])
        (Option.isNone_iff_eq_none.mp h) l
      have he : ∑ i, ∑ j, l i * ((Q i j - S i j : ℚ) : ℝ) * l j =
          l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) - l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l) := by
        simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      have hz : (l ⬝ᵥ fun i => (d i : ℝ)) = 0 := by simp [hd, dotProduct]
      rw [hz, abs_zero, zero_add, Real.sq_sqrt (hSl l)]
      linarith [he ▸ this]
    -- a center elsewhere: the weights that the search found
    · obtain ⟨p, hp, hp', hp''⟩ := Ellipsoid.aux_found 60 le_rfl one_pos le_rfl h
      have := negativeDirection_eq_none
        (fun i j => by simp only [hq i j, hs i j, mul_comm (d i)]) hp'' l
      -- the form of the difference, term by term
      have he : ∑ i, ∑ j, l i * ((Q i j - d i * d j / (1 - p) - S i j / p : ℚ) : ℝ) * l j =
          l ⬝ᵥ (Q.map (Rat.cast : ℚ → ℝ) *ᵥ l) - ((l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 / (1 - p) +
            l ⬝ᵥ (S.map (Rat.cast : ℚ → ℝ) *ᵥ l) / p) := by
        have hdd : (l ⬝ᵥ fun i => (d i : ℝ)) ^ 2 =
            ∑ i, ∑ j, l i * (d i : ℝ) * (l j * (d j : ℝ)) := by
          rw [sq, dotProduct, Finset.sum_mul_sum]
        rw [hdd]
        simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, Finset.sum_div,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      -- the weighted mean of the squares
      have hm := Ellipsoid.aux_mean (a := l ⬝ᵥ fun i => (d i : ℝ)) (hSl l)
        (p := (p : ℝ)) (by exact_mod_cast hp) (by exact_mod_cast hp')
      linarith [he ▸ this]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun l => ?_, fun l => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hq i j]
  · simpa using (sq_nonneg _).trans (key l)
  · exact Real.le_sqrt_of_sq_le (key l)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

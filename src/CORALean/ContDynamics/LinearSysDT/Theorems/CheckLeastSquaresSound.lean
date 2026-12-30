module

public import CORALean.ContDynamics.LinearSysDT.Operations.CheckLeastSquares
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

@[expose] public section

/-!
# Accepted predictions fit as well as any coefficients, up to the tolerance

## Inputs
* `tol` – tolerance
* `X` – regressors
* `Y` – outputs
* `P` – predictions

## Hypotheses
* `h` – the check accepts

## Conclusion
* no real coefficients on the regressors have a sum of squares smaller than that of `P` by more
  than `tol`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix

variable {N r q : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A solution of the normal equations minimizes the sum of squares of one output. -/
private theorem LinearSysDT.aux_normal_min (A : Matrix (Fin N) (Fin r) ℝ) (b : Fin N → ℝ)
    (v w : Fin r → ℝ) (h : Aᵀ *ᵥ (A *ᵥ v) = Aᵀ *ᵥ b) : -- --- CONCL ---
    ∑ k, ((A *ᵥ v) k - b k) ^ 2 ≤ ∑ k, ((A *ᵥ w) k - b k) ^ 2 := by -- --- PROOF ---
  set e := A *ᵥ v - b with he
  set d := A *ᵥ (w - v) with hd
  -- the residual is orthogonal to the range of `A`
  have horth : d ⬝ᵥ e = 0 := by
    have h0 : Aᵀ *ᵥ e = 0 := by rw [he, mulVec_sub, h, sub_self]
    rw [hd, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h0, zero_dotProduct]
  have hw : ∀ k, (A *ᵥ w) k - b k = d k + e k := fun k => by
    simp only [hd, he, mulVec_sub, Pi.sub_apply]; ring
  have hcross : ∑ k, d k * e k = 0 := horth
  have hsum : ∑ k, (d k + e k) ^ 2 = ∑ k, d k ^ 2 + ∑ k, e k ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hcross, mul_zero,
      add_zero]
  have hv : ∑ k, ((A *ᵥ v) k - b k) ^ 2 = ∑ k, e k ^ 2 := rfl
  have hw' : ∑ k, ((A *ᵥ w) k - b k) ^ 2 = ∑ k, d k ^ 2 + ∑ k, e k ^ 2 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by rw [hw k]
  rw [hv, hw']
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => sq_nonneg _)


/-- The same for any `V` that solves the normal equations. -/
private theorem LinearSysDT.aux_least_of_normal {tol : ℚ} {X : Matrix (Fin N) (Fin r) ℚ}
    {Y P : Matrix (Fin N) (Fin q) ℚ} {V : Matrix (Fin r) (Fin q) ℚ}
    (hnormal : ∀ a j, (Xᵀ * (X * V)) a j = (Xᵀ * Y) a j)
    (hle : (∑ k, ∑ j, ((P - Y) k j) ^ 2) ≤ (∑ k, ∑ j, ((X * V - Y) k j) ^ 2) + tol)
    (W : Matrix (Fin r) (Fin q) ℝ) : -- --- CONCL ---
    (∑ k, ∑ j, ((P k j : ℝ) - Y k j) ^ 2)
      ≤ (∑ k, ∑ j, ((X.map (Rat.cast : ℚ → ℝ) * W - Y.map (Rat.cast : ℚ → ℝ)) k j) ^ 2)
        + tol := by -- --- PROOF ---
  set c := (Rat.castHom ℝ)
  -- the accepted inequality, over ℝ
  have hmap : ∀ k j,
      (X.map c * V.map c - Y.map c) k j = (((X * V - Y) k j : ℚ) : ℝ) := fun k j => by
    rw [← Matrix.map_mul, Matrix.sub_apply, Matrix.sub_apply, Rat.cast_sub]
    rfl
  have hreal : (∑ k, ∑ j, ((P k j : ℝ) - Y k j) ^ 2)
      ≤ (∑ k, ∑ j, ((X.map c * V.map c - Y.map c) k j) ^ 2) + tol := by
    simp only [hmap]
    have := (Rat.cast_le (K := ℝ)).mpr hle
    simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_pow, Matrix.sub_apply, Rat.cast_sub]
      using this
  -- the normal equations, over ℝ
  have hNE : (X.map c)ᵀ * (X.map c * V.map c) = (X.map c)ᵀ * Y.map c := by
    have hq : Xᵀ * (X * V) = Xᵀ * Y := Matrix.ext hnormal
    have := congrArg (fun A : Matrix (Fin r) (Fin q) ℚ => A.map c) hq
    simpa only [Matrix.map_mul, Matrix.transpose_map] using this
  -- column by column, the solution is the minimum
  refine hreal.trans (add_le_add ?_ le_rfl)
  rw [Finset.sum_comm]
  refine le_of_le_of_eq (Finset.sum_le_sum fun j _ => ?_) Finset.sum_comm
  have hj : (X.map c)ᵀ *ᵥ (X.map c *ᵥ fun a => V.map c a j)
      = (X.map c)ᵀ *ᵥ fun k => Y.map c k j := by
    funext a
    exact congrFun (congrFun hNE a) j
  exact LinearSysDT.aux_normal_min (X.map c) (fun k => Y.map c k j) _ (fun a => W a j) hj


-- =======================================  MAIN THEOREM  ======================================= --

theorem LinearSysDT.checkLeastSquares_sound {tol : ℚ} {X : Matrix (Fin N) (Fin r) ℚ}
    {Y P : Matrix (Fin N) (Fin q) ℚ}
    (h : LinearSysDT.checkLeastSquares tol X Y P = true) : -- --- CONCL ---
    ∀ W : Matrix (Fin r) (Fin q) ℝ,
      (∑ k, ∑ j, ((P k j : ℝ) - Y k j) ^ 2)
        ≤ (∑ k, ∑ j, ((X.map (Rat.cast : ℚ → ℝ) * W - Y.map (Rat.cast : ℚ → ℝ)) k j) ^ 2)
          + tol := by -- --- PROOF ---
  intro W
  unfold LinearSysDT.checkLeastSquares at h
  split at h
  · exact absurd h Bool.false_ne_true
  -- the solution that the check computed
  obtain ⟨hnormal, hle⟩ := of_decide_eq_true h
  exact LinearSysDT.aux_least_of_normal hnormal hle W

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

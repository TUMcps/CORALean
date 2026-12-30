module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Ellipsoid.Float.Theorems.CheckRankSound
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A rank that passes the check is the numerical rank of the generators

## Inputs
* `k` – number of generators or vectors
* `r` – the claimed radius
* `s` – the claimed value
* `tol` – tolerance
* `G` – the generators
* `V` – witness directions, one family
* `W` – witness directions, the other family

## Hypotheses
* `h` – the check passes

## Conclusion
* `r + s = n`, the generators reach above `tol |x|` along every `x ≠ 0` of the image of `V` and at
  most `tol |x|` along that of `W`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open Matrix

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem Zonotope.checkRank_sound {k r s : ℕ} {tol : ℚ} {G : Fin k → Fin n → ℚ}
    {V : Matrix (Fin n) (Fin r) ℚ} {W : Matrix (Fin n) (Fin s) ℚ}
    (h : Zonotope.checkRank tol G V W = true) : -- --- CONCL ---
    r + s = n ∧
      (∀ c : Fin r → ℝ, c ≠ 0 →
        let x := V.map (Rat.cast : ℚ → ℝ) *ᵥ c
        x ≠ 0 ∧ (tol : ℝ) ^ 2 * (x ⬝ᵥ x) < ∑ j, (x ⬝ᵥ fun i => (G j i : ℝ)) ^ 2) ∧
      ∀ c : Fin s → ℝ, c ≠ 0 →
        let x := W.map (Rat.cast : ℚ → ℝ) *ᵥ c
        x ≠ 0 ∧
          ∑ j, (x ⬝ᵥ fun i => (G j i : ℝ)) ^ 2 ≤ (tol : ℝ) ^ 2 * (x ⬝ᵥ x) := by -- --- PROOF ---
  simp only [Zonotope.checkRank, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hn, hV, hW⟩ := Ellipsoid.checkRank_sound h
  -- the form of `G Gᵀ` is the sum of the squares along the generators
  have e : ∀ x : Fin n → ℝ, x ⬝ᵥ ((Matrix.map (fun i j => ∑ k, G k i * G k j)
      (Rat.cast : ℚ → ℝ)) *ᵥ x) = ∑ j, (x ⬝ᵥ fun i => (G j i : ℝ)) ^ 2 := by
    intro x
    have : (Matrix.map (fun i j => ∑ k, G k i * G k j) (Rat.cast : ℚ → ℝ)) =
        (Matrix.of fun i k => (G k i : ℝ)) * (Matrix.of fun i k => (G k i : ℝ))ᵀ := by
      ext i j
      simp [Matrix.mul_apply]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, pow_two]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ((Matrix.of fun i k => (G k i : ℝ))ᵀ *ᵥ x) j = ∑ i, x i * (G j i : ℝ) := by
      simp [mulVec, dotProduct, mul_comm]
    rw [this]
  -- both bounds, with the form written out
  rw [Rat.cast_pow] at hV hW
  refine ⟨hn, fun c hc => ?_, fun c hc => ?_⟩
  · have := hV c hc
    simp only [e] at this
    exact this
  · have := hW c hc
    simp only [e] at this
    exact this

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

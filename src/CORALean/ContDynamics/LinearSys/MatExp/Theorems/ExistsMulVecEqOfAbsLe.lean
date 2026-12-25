module

public import CORALean.Global.Tensor
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Sign
public import Mathlib.Data.Sign.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A vector within `W |y|` is `N y` with `|N| ≤ W`

## Inputs
* `W` – entrywise bound
* `y` – vector
* `ρ` – target

## Hypotheses
* `hW` – bound nonnegative
* `h` – target within `W |y|`

## Conclusion
* a matrix within `W` maps `y` to `ρ`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix

variable {m n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem exists_mulVec_eq_of_abs_le {W : Mat ℝ m n} (hW : ∀ i j, 0 ≤ W i j) {y : Vec ℝ n}
    {ρ : Vec ℝ m} (h : ∀ i, |ρ i| ≤ (W *ᵥ fun j => |y j|) i) : -- --- CONCL ---
    ∃ N : Mat ℝ m n, (∀ i j, |N i j| ≤ W i j) ∧ N *ᵥ y = ρ := by -- --- PROOF ---
  set s : Vec ℝ m := W *ᵥ fun j => |y j| with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    show 0 ≤ ∑ j, W i j * |y j|
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (abs_nonneg _)
  have hq : ∀ i, |ρ i / s i| ≤ 1 := fun i => by
    rw [abs_div, abs_of_nonneg (hs0 i)]
    exact div_le_one_of_le₀ (h i) (hs0 i)
  have hsign : ∀ x : ℝ, |(SignType.sign x : ℝ)| ≤ 1 := fun x => by
    rcases lt_trichotomy x 0 with hx | hx | hx <;> simp [hx]
  -- each row is the rows of `W` with the signs of `y`, scaled to the target
  refine ⟨fun i j => ρ i / s i * (W i j * SignType.sign (y j)), fun i j => ?_, funext fun i => ?_⟩
  · rw [abs_mul, abs_mul, abs_of_nonneg (hW i j)]
    refine (mul_le_mul (hq i) (mul_le_of_le_one_right (hW i j) (hsign _))
      (mul_nonneg (hW i j) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
  · have hsum : ∑ j, ρ i / s i * (W i j * SignType.sign (y j)) * y j = ρ i / s i * s i := by
      rw [show s i = ∑ j, W i j * |y j| from rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sign_mul_self (y j)]
      ring
    refine hsum.trans ?_
    rcases eq_or_ne (s i) 0 with h0 | h0
    · have : ρ i = 0 := abs_nonpos_iff.mp ((h i).trans_eq h0)
      rw [this, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h0

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

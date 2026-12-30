module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The growth of few roundings

`j` roundings with a relative error `u` grow a number by little more than `j u` where `j u` is
small.

## Inputs
* `u` – relative error of an operation
* `j` – number of operations

## Hypotheses
* `hu` – the relative error is not negative
* `hj` – few enough operations

## Conclusion
* the factor of the growth is at most `1 + 1024 / 1023 j u`
-/

-- Authors:       Claude Opus 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =======================================  MAIN THEOREM  ======================================= --

theorem one_add_pow_le {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : (j : ℝ) * u
    ≤ 1 / 1024) : -- --- CONCL ---
    (1 + u) ^ j ≤ 1 + 1024 / 1023 * (j * u) := by -- --- PROOF ---
  -- `(1 + u) ^ j (1 - j u) ≤ 1`
  have key : ∀ i : ℕ, (1 + u) ^ i * (1 - i * u) ≤ 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : (1 + u) * (1 - ((i + 1 : ℕ) : ℝ) * u) ≤ 1 - i * u := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (mul_nonneg hu hu), mul_nonneg hu hu]
      calc (1 + u) ^ (i + 1) * (1 - ((i + 1 : ℕ) : ℝ) * u)
          = (1 + u) ^ i * ((1 + u) * (1 - ((i + 1 : ℕ) : ℝ) * u)) := by ring
        _ ≤ (1 + u) ^ i * (1 - i * u) := mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ 1 := ih
  have hju : 0 ≤ (j : ℝ) * u := by positivity
  refine le_of_mul_le_mul_right ((key j).trans ?_) (by linarith : 0 < 1 - (j : ℝ) * u)
  nlinarith

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

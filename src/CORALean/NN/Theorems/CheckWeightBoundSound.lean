module

public import CORALean.NN.Operations.CheckWeightBound
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Weights that pass the check lie within the bound

## Inputs
* `tol` – relative tolerance
* `k` – number of inputs
* `w` – the weights
* `i` – an entry

## Hypotheses
* `h` – the check passes

## Conclusion
* the weight is at most `(1 + tol) / √k` in magnitude
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NeuralNetwork.checkWeightBound_sound {tol : ℚ} {k : ℕ} {w : Fin n → ℚ}
    (h : NeuralNetwork.checkWeightBound tol k w = true) (i : Fin n) : -- --- CONCL ---
    |(w i : ℝ)| ≤ (1 + tol) / Real.sqrt k := by -- --- PROOF ---
  unfold NeuralNetwork.checkWeightBound at h
  split_ifs at h with htn hkn
  simp only [decide_eq_true_eq] at h
  have ht : 0 ≤ tol := not_lt.mp htn
  have hk : 0 < k := Nat.pos_of_ne_zero hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht' : (0 : ℝ) ≤ 1 + tol := by exact_mod_cast (by linarith : (0 : ℚ) ≤ 1 + tol)
  -- compare the squares
  have h2 : ((w i : ℝ) * Real.sqrt k) ^ 2 ≤ (1 + tol) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk'.le]
    exact_mod_cast h i
  have h3 := abs_le_of_sq_le_sq h2 ht'
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
  rwa [le_div_iff₀ (Real.sqrt_pos.mpr hk')]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

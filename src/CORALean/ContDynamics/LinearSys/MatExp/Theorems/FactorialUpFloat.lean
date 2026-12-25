module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.FactorialUpFloat
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

/-!
# `MatExp.factorialUp` is at least the factorial

## Inputs
* `k` – the factorial's argument

## Hypotheses
* none

## Conclusion
* `k!` is at most the float
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

/-- `MatExp.factorialUp` bounds a factorial from above. -/
theorem MatExp.factorial_le_factorialUp (k : ℕ) : -- --- CONCL ---
    (Nat.factorial k : ℝ) ≤ toReal (MatExp.factorialUp (𝕋 := 𝕋) k) := by -- --- PROOF ---
  induction k with
  | zero => rw [MatExp.factorialUp, toReal_one, Nat.factorial_zero, Nat.cast_one]
  | succ k ih =>
    -- the factor never undershoots `k + 1`, and both factors are nonnegative
    have hc := le_nsmulUp (k + 1) (one : 𝕋)
    rw [toReal_one, mul_one] at hc
    rw [MatExp.factorialUp, Nat.factorial_succ, Nat.cast_mul]
    refine le_trans ?_ (mul_le_mulUp _ _)
    exact mul_le_mul hc ih (by positivity) (le_trans (by positivity) hc)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# The leading exponent of a rational

The place of the leading bit of `|q|`, from the lengths of numerator and denominator; for `q = 0`
it means nothing.

## Inputs
* `q` – rational

## Output
* exponent of the leading bit
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The exponent `k` of `2 ^ k ≤ |q| < 2 ^ (k + 1)`, for `q ≠ 0`. -/
def leadingExponent (q : ℚ) : ℤ :=
  let k : ℤ := (Nat.log2 q.num.natAbs : ℤ) - (Nat.log2 q.den : ℤ)
  if (2 : ℚ) ^ k ≤ |q| then k else k - 1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

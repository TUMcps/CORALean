module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-!
# Multiples of a unit `2 ^ e`

The rationals `k · 2 ^ e` with an integer `k`: the numbers of a binary format are multiples of the
unit of their last place, and of its least unit.

## Inputs
* `e` – exponent of the unit
* `x` – number

## Output
* the condition on the number
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- A multiple of the unit `2 ^ e`. -/
def IsUnitMultiple (e : ℤ) (x : ℚ) : Prop := ∃ k : ℤ, x = k * 2 ^ e

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.LeadingExponent
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# The numbers of a binary format and the nearest one

A binary format with gradual underflow and no greatest number: the multiples `m · 2 ^ e` with at
most `p` bits and `e` from `emin` on (binary64: `p = 53`, `emin = -1074`). `IsNearest` leaves the
rule for ties open; `IsLeastAbove` and `IsGreatestBelow` are the directed roundings.

## Inputs
* `p` – bits
* `emin` – exponent of the least unit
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

/-- A number of the format: at most `p` bits (or `2 ^ p` itself) in units from `2 ^ emin` on. -/
def IsFormat (p : ℕ) (emin : ℤ) (x : ℚ) : Prop :=
  ∃ m e : ℤ, emin ≤ e ∧ |m| ≤ 2 ^ p ∧ x = m * 2 ^ e

/-- `r` is a number of the format nearest to `x`, whatever the rule for ties. -/
structure IsNearest (p : ℕ) (emin : ℤ) (x r : ℚ) : Prop where
  format : IsFormat p emin r
  le (y : ℚ) (hy : IsFormat p emin y) : |r - x| ≤ |y - x|

variable {p : ℕ} {emin : ℤ}

/-- `r` is the least number of the format at or above `x`. -/
def IsLeastAbove (p : ℕ) (emin : ℤ) (x r : ℚ) : Prop :=
  IsFormat p emin r ∧ x ≤ r ∧ ∀ y, IsFormat p emin y → x ≤ y → r ≤ y

/-- `r` is the greatest number of the format at or below `x`. -/
def IsGreatestBelow (p : ℕ) (emin : ℤ) (x r : ℚ) : Prop :=
  IsFormat p emin r ∧ r ≤ x ∧ ∀ y, IsFormat p emin y → y ≤ x → y ≤ r

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

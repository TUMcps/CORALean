module

public import CORALean.Global.Float.Instances.Dyadic.Dyadic
public import CORALean.Global.Float.LeadingExponent
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Rounding up in a binary format

`ulpAt` is the unit in the last place of the format at `q`, as `nearestAt` takes it, and `ceilAt`
the least multiple of it at or above `q`: the least number of the format there
(`ceilAt_isLeastAbove`).

## Inputs
* `p` – bits
* `emin` – exponent of the least unit
* `q` – number

## Output
* the unit's exponent, and the rounded number
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The unit in the last place of the format at `q`, as an exponent. -/
def ulpAt (p : ℕ) (emin : ℤ) (q : ℚ) : ℤ := max (leadingExponent q - (p - 1)) emin

/-- The least number of the format at or above `q`. -/
def ceilAt (p : ℕ) (emin : ℤ) (q : ℚ) : Dyadic p :=
  if q = 0 then ⟨0, 0⟩ else ⟨⌈q / 2 ^ ulpAt p emin q⌉, ulpAt p emin q⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

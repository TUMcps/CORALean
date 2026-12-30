module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# Checking that regions cover a range

The regions, each with its ends, reach from `a` to `b` without a gap: each starts at or below the
end of the one before, the first at or below `a`, the last ends at or above `b`. Exact, in ℚ.

## Inputs
* `a` – lower end of the range
* `b` – upper end of the range
* `R` – the ends of the regions in order

## Output
* whether the regions reach across the range
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether the regions, in order, reach from `a` to `b` without a gap. -/
def regionsCover (a b : 𝕋) (R : List (𝕋 × 𝕋)) : Bool :=
  match R with
  | [] => false
  | r :: rest => decide (ToRat.toRat r.1 ≤ ToRat.toRat a) &&
      (decide (ToRat.toRat b ≤ ToRat.toRat r.2) || regionsCover r.2 b rest)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

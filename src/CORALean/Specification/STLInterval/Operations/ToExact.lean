module

public import CORALean.Global.Float.ToExact
public import CORALean.Specification.STLInterval.STLInterval

@[expose] public section

/-!
# `STLInterval.toExact`: the bounds as exact rationals

The same interval with its bounds decoded to `ExactRat`, where a difference of bounds does not
round. The flags stay.

## Inputs
* none

## Output
* interval with exact rational bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The interval with its bounds as exact rationals. -/
def STLInterval.toExact : STLInterval 𝕋 → STLInterval ExactRat
  | .empty => .empty
  | .nonempty l none lc rc hu hlt h0 => .nonempty (Float.toExact l) none lc rc (fun _ => hu rfl)
      (by rwa [toReal_toExact]) (by rwa [toReal_toExact])
  | .nonempty l (some u) lc rc _ hlt h0 =>
    .nonempty (Float.toExact l) (some (Float.toExact u)) lc rc (fun h => nomatch h)
      (by rwa [toReal_toExact, show STLInterval.toEReal (some (Float.toExact u)) =
        STLInterval.toEReal (some u) from congrArg Real.toEReal (toReal_toExact u)])
      (by rwa [toReal_toExact])

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# CORA.cpp's interval of two scalars

CORA.cpp's `ScalarInterval` (`scalar_interval.h`): the sum, the hull of four corners and the
product in which a corner with a factor `0` is `0`, an infinite other factor included. The lower
ends round down and the upper ends up, at `nearest` both are CORA.cpp's rounding. A NaN operand is
the caller's to refuse.

## Inputs
* `a` – first interval, its ends
* `b` – second interval, its ends

## Output
* the interval of the operation
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The sum of two intervals. -/
def scalarPlusFloat (a b : 𝕋 × 𝕋) : 𝕋 × 𝕋 := (addDown a.1 b.1, addUp a.2 b.2)

/-- The hull of the four corners, each given from below and from above, in the order `lo lo`,
`lo hi`, `hi lo`, `hi hi`. -/
def scalarHullFloat (lo hi : 𝕋 × 𝕋 × 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  (minimum (minimum (minimum lo.1 lo.2.1) lo.2.2.1) lo.2.2.2,
    maximum (maximum (maximum hi.1 hi.2.1) hi.2.2.1) hi.2.2.2)

/-- The product of two intervals, a corner with a factor `0` being `0`. -/
def scalarTimesFloat (a b : 𝕋 × 𝕋) : 𝕋 × 𝕋 :=
  let isZero (x : 𝕋) : Bool := le x zero && le zero x
  let down (x y : 𝕋) : 𝕋 := if isZero x || isZero y then zero else mulDown x y
  let up (x y : 𝕋) : 𝕋 := if isZero x || isZero y then zero else mulUp x y
  scalarHullFloat (down a.1 b.1, down a.1 b.2, down a.2 b.1, down a.2 b.2)
    (up a.1 b.1, up a.1 b.2, up a.2 b.1, up a.2 b.2)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

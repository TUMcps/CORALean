module

public import CORALean.ContSet.Interval.Float.Interval
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `Interval.quotient`

The entrywise quotient of two boxes, each end one rounded division of two ends:
`Interval.rdivide` multiplies by the rounded reciprocal instead, which rounds twice. A divisor
below `0` is negated with the dividend, both exactly.

## Inputs
* `I` – dividend
* `J` – divisor

## Output
* box holding every quotient, if no entry of the divisor holds `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The least and the greatest quotient of the ends, the divisor above `0`. -/
def Interval.quotient (I J : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) where
  inf := fun i =>
    if ltStrict zero (J.inf i) then
      minimum (divDown (I.inf i) (J.inf i)) (divDown (I.inf i) (J.sup i))
    else minimum (divDown (neg (I.sup i)) (neg (J.sup i))) (divDown (neg (I.sup i)) (neg (J.inf i)))
  sup := fun i =>
    if ltStrict zero (J.inf i) then
      maximum (divUp (I.sup i) (J.inf i)) (divUp (I.sup i) (J.sup i))
    else maximum (divUp (neg (I.inf i)) (neg (J.sup i))) (divUp (neg (I.inf i)) (neg (J.inf i)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

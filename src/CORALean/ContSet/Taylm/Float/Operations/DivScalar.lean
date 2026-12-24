module

public import CORALean.ContSet.Taylm.Float.Operations.Basic
public import CORALean.ContSet.Taylm.Float.Operations.BoundsMono
public import CORALean.ContSet.Taylm.Float.Operations.Scale
public import CORALean.ContSet.Taylm.Float.Operations.TimesZeroInf

@[expose] public section

/-!
# `Taylm.divScalar`

A Taylor model divided by a number as CORA.cpp's `Taylm::rdivide` computes it, the model scaled by
`1 / s`, with what rounding the reciprocal costs in the remainder: the width of its enclosure times
the range of the model, `0` at round-to-nearest, where the numbers are CORA.cpp's bit for bit.

## Inputs
* `T` – Taylor model
* `s` – divisor

## Output
* model of the quotient, or `none` where the sign of `s` is not certified
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.divScalar (T : Taylm 𝕋 n) (s : 𝕋) : Option (Taylm 𝕋 n) :=
  -- 1. the reciprocal between two floats, by the sign of `s`
  let I : Option (Interval 𝕋) :=
    if ltStrict zero s then some ⟨divDown one s, divUp one s⟩
    else if ltStrict s zero then some ⟨neg (divUp one (neg s)), neg (divDown one (neg s))⟩
    else none
  -- 2. the scaled model, and the distance of the reciprocal times the range
  I.map fun I => (T.scale I.sup).widened
    (Taylm.timesZeroInf ⟨subDown I.inf I.sup, zero⟩ T.boundsMono)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

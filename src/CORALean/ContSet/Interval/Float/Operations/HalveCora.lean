module

public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Quotient

@[expose] public section

/-!
# `Interval.halveCora`

Half of a box by the division by `1 + 1`, as CORA.cpp divides by `2`: at round-to-nearest `half` of
a subnormal is `NaN`, the quotient is not. The divisor is the box of the two roundings of `1 + 1`;
`Interval.halve` stands in for a scalar that cannot certify it to be positive.

## Inputs
* `I` – box

## Output
* box holding the half of every member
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

/-- The quotient by `1 + 1`. -/
def Interval.halveCora (I : Interval (Vec 𝕋 n)) : Interval (Vec 𝕋 n) :=
  if ltStrict zero (addDown one one : 𝕋) then
    I.quotient ⟨fun _ => addDown one one, fun _ => addUp one one⟩
  else I.halve

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

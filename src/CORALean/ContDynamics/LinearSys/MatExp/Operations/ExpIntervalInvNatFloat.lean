module

public import CORALean.ContSet.Interval.Float.Operations.Smul

@[expose] public section

/-!
# An interval matrix divided by a count

The box times `[1/i]`, the reciprocal of the count bracketed: at round-to-nearest CORA.cpp's
`X * (1.0 / i)`.

## Inputs
* `i` – divisor
* `I` – interval matrix

## Output
* interval matrix enclosing `I / i`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box scaled by the bracketed reciprocal of `i`. -/
def MatExp.invNatSmul (i : ℕ) (I : Interval (Mat 𝕋 n n)) : Interval (Mat 𝕋 n n) :=
  Interval.smul (divDown one (nsmulUp i one)) (divUp one (nsmulDown i one)) I

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

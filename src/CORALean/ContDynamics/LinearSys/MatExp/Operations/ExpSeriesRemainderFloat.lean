module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The remainder bound of the Taylor series as CORA.cpp computes it

`aux_remainder` of `expm_taylor_horner_scaling.cpp`: `a^(N+1) / (N+1)!`, factor by factor, over
`1 - a / (N+2)`. Every operation is rounded towards a larger bound.

## Inputs
* `a` – bound of the norm of the matrix
* `N` – order of the series

## Output
* the bound, `none` if the denominator is not above zero
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `a / 1 * a / 2 * ... * a / k`, `none` if a count is not above zero. -/
@[step_of MatExp.expSeriesRemainder]
def MatExp.step_powerOverFactorial (a : 𝕋) : ℕ → Option 𝕋
  | 0 => some one
  | k + 1 => (MatExp.step_powerOverFactorial a k).bind fun f =>
      let count : 𝕋 := nsmulDown (k + 1) one
      if ltStrict zero count then some (mulUp f (divUp a count)) else none


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The bound of the terms past order `N`. -/
def MatExp.expSeriesRemainder (a : 𝕋) (N : ℕ) : Option 𝕋 :=
  let count : 𝕋 := nsmulDown (N + 2) one
  let denominator := addDown one (neg (divUp a count))
  if ltStrict zero count && ltStrict zero denominator then
    (MatExp.step_powerOverFactorial a (N + 1)).map fun f => divUp f denominator
  else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

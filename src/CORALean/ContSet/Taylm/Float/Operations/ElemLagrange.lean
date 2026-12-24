module

public import CORALean.ContSet.Taylm.Float.Operations.ComposeLagrange
public import CORALean.Global.StepOf

@[expose] public section

/-!
# `Taylm.elemLagrange`

An elementary function of a Taylor model in the order of CORA.cpp's `Taylm::sin`, `cos`, `tan`,
`exp`, `log`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh` and `sqrt`: the series around the
constant term and its signed Lagrange remainder (`Taylm.composeLagrange`), the remainder added to
the series' (`Taylm.widened`); `none` where the function is not certified smooth on the hull of the
expansion (`Taylm.taylorCoefRange`). Bit for bit CORA.cpp's at round-to-nearest, and an enclosure
at every guaranteed format (`Taylm.elemLagrange_outer`).

## Inputs
* `p` – the first tuning parameter of the interval functions
* `k` – the second tuning parameter of the interval functions
* `f` – the function
* `T` – Taylor model

## Output
* the model of `f(T)`, or `none` outside the domain
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Taylm.elemLagrange (p k : ℕ) (f : Taylm.TaylorFunction) (T : Taylm 𝕋 n) :
    Option (Taylm 𝕋 n) :=
  -- 1. the series around the constant term and its Lagrange remainder
  (Taylm.composeLagrange p k f T).map fun S =>
    -- 2. the remainder joins that of the series
    S.1.widened S.2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

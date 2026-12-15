module

@[expose] public section

/-!
# `Taylm.TaylorFunction`

The elementary functions a Taylor model is expanded in, as CORA.cpp's enum `TaylorFunction` of
`priv_compose.h` lists them: one tag each, which `Taylm.taylorCoefRange` reads to pick the
coefficients `f⁽ᵏ⁾(x) / k!` and `Taylm.composeLagrange` to expand. `inverse` is `1 / x`, the
divisor of `rdivide`. `sqrt`'s coefficients `C(1/2, k) x^(1/2 - k)` are `C(1/2, k) √x / xᵏ`, the
power a repeated product, as CORA.cpp computes them.

## Inputs
* none

## Output
* the tag of one elementary function
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- An elementary function of CORA.cpp's Taylor-model expansion: `sin`, `cos`, `tan`, `exp`,
`log`, `asin`, `acos`, `atan`, `sinh`, `cosh`, `tanh`, `sqrt`, or `inverse` (`1 / x`). -/
inductive Taylm.TaylorFunction
  | sin
  | cos
  | tan
  | exp
  | log
  | asin
  | acos
  | atan
  | sinh
  | cosh
  | tanh
  | sqrt
  | inverse

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

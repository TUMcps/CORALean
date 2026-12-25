module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `k!` rounded up

The factorial as a product with every step rounded up, the upper end beside `MatExp.factorialDown`.

## Inputs
* none

## Output
* a float at least `k!`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `k!`, every product rounded up. -/
def MatExp.factorialUp : ℕ → 𝕋
  | 0 => one
  | k + 1 => mulUp (nsmulUp (k + 1) one) (MatExp.factorialUp k)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

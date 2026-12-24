module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `x³` rounded down

As CORA.cpp's `x² x`: the square rounded either way, the smaller product; at nearest `(x x) x`.

## Inputs
* `x` – the number to cube

## Output
* a scalar at most `x³`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def cubeDown (x : 𝕋) : 𝕋 :=
  minimum (mulDown (mulDown x x) x) (mulDown (mulUp x x) x)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `x³` rounded up

As CORA.cpp's `x² x`: the square rounded either way, the larger product; at nearest `(x x) x`.

## Inputs
* `x` – the number to cube

## Output
* a scalar at least `x³`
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

def cubeUp (x : 𝕋) : 𝕋 :=
  maximum (mulUp (mulUp x x) x) (mulUp (mulDown x x) x)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

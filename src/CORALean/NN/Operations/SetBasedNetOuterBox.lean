module

public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The box of the bounds

CORA.cpp's `aux_boxes`: the property's box joined with its ends rounded to the dtype of the search,
so that the points of the search lie in it as well.

## Inputs
* `round32` – rounding to the dtype of the search
* `l` – lower ends
* `u` – upper ends

## Output
* the lower and the upper ends of the box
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

def SetBasedNet.outerBox (round32 : 𝕋 → 𝕋) (l u : Vec 𝕋 n) : Vec 𝕋 n × Vec 𝕋 n :=
  (fun j => minimum (l j) (round32 (l j)), fun j => maximum (u j) (round32 (u j)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

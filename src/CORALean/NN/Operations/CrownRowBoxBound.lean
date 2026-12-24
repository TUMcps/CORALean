module

public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# A lower bound of a row over a box

CORA.cpp's last step of `priv_backward_lower`, `μ · x₀ - |μ| · r + c`, less the slack and the row's
gap at `|x₀| + r`, both `+0` at nearest.

## Inputs
* `ρ` – the row on the inputs
* `x₀` – the box's center
* `r` – the box's radius

## Output
* the lower bound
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

def CrownRow.boxBound (ρ : CrownRow 𝕋 n) (x₀ r : Vec 𝕋 n) : 𝕋 :=
  -- 1. CORA.cpp's bound, `μ · x₀ - |μ| · r + c`
  let v := addDown (subDown (dotDown ρ.row x₀) (dotUp (fun j => absolute (ρ.row j)) r)) ρ.const
  -- 2. less the slack and the input's gap at `|x₀| + r`
  subDown v (addUp ρ.slack (dotUp ρ.gap fun j => addUp (absolute (x₀ j)) (r j)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

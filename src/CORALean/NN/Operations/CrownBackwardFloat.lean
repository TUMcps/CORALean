module

public import CORALean.NN.Operations.CrownNetBackwardRow

@[expose] public section

/-!
# `CrownNet.backward` in floats

CROWN's backward pass in CORA.cpp's order (`priv_backward_lower`) from the row `Λ` on the outputs,
which has no gap: `CrownNet.backwardRow`.

## Inputs
* `F` – the chain
* `Λ` – the row on the outputs

## Output
* the row on the inputs, its gap, the constant and the slack
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.backward (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) : CrownRow 𝕋 n :=
  F.backwardRow ⟨Λ, fun _ => zero, zero, zero⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

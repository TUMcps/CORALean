module

public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# Two chains one after the other

The layers of `F` and then those of `G`.

## Inputs
* none

## Output
* the joined chain
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.append : {n m k : ℕ} → CrownNet 𝕋 n m → CrownNet 𝕋 m k → CrownNet 𝕋 n k
  | _, _, _, .nil, G => G
  | _, _, _, .linear W b rest, G => .linear W b (rest.append G)
  | _, _, _, .act p l u sl bl su bu rest, G => .act p l u sl bl su bu (rest.append G)
  | _, _, _, .split m rest, G => .split m (rest.append G)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Definitions.CrownChain

@[expose] public section

/-!
# Two chains of every kind of layer one after the other

The layers of the first chain and then those of the second.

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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.append : {n m k : ℕ} → CrownChain 𝕋 n m → CrownChain 𝕋 m k →
    CrownChain 𝕋 n k
  | _, _, _, .nil, G => G
  | _, _, _, .linear W b rest, G => .linear W b (rest.append G)
  | _, _, _, .act p R l u rest, G => .act p R l u (rest.append G)
  | _, _, _, .product l u m bl bu w rest, G => .product l u m bl bu w (rest.append G)
  | _, _, _, .softmax S rest, G => .softmax S (rest.append G)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

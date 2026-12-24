module

public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# The bounds of a recorded ReLU chain

The boxes `[l, u]` of the inputs of the activations of a chain, activation layer by activation
layer: what every bound of the chain reads, after `CrownNet.tighten` cut by CROWN's bounds.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain

## Output
* per activation layer the lower and the upper bounds of its inputs
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.layerBounds {n k : ℕ} (F : CrownNet 𝕋 n k) : List (Array 𝕋 × Array 𝕋) :=
  match F with
  | .nil => []
  | .linear _ _ rest => rest.layerBounds
  | .act _ l u _ _ _ _ rest => (Array.ofFn l, Array.ofFn u) :: rest.layerBounds
  | .split _ rest => rest.layerBounds

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

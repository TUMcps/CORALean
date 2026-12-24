module

public import CORALean.NN.Definitions.CrownChain

@[expose] public section

/-!
# The bounds of the layers of a chain

The bounds of the inputs of every activation, a softmax's exponentials and sums apart.

## Inputs
* none

## Output
* the lower and the upper bounds per layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.layerBounds : {n k : ℕ} → CrownChain 𝕋 n k → List (Array 𝕋 × Array 𝕋)
  | _, _, .nil => []
  | _, _, .linear _ _ rest => rest.layerBounds
  | _, _, .act _ _ l u rest => (Array.ofFn l, Array.ofFn u) :: rest.layerBounds
  | _, _, .product l u _ _ _ _ rest => (Array.ofFn l, Array.ofFn u) :: rest.layerBounds
  | _, _, .softmax S rest => (Array.ofFn S.l, Array.ofFn S.u) ::
      (Array.ofFn S.l', Array.ofFn S.u') :: rest.layerBounds

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

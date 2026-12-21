module

public import CORALean.NN.Definitions.ReluLayerFloat

@[expose] public section

/-!
# The output width of the layers `{W, b, relu}`

The width after the layers, each reading the outputs of the one before (`n` inputs first); a layer
whose columns do not match the width so far ends the chain there.

## Inputs
* `n` – the inputs
* `L` – the layers

## Output
* the width of the chain's output
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.outDim (n : ℕ) (L : List (ReluLayer 𝕋)) : ℕ :=
  match L with
  | [] => n
  | L :: rest => if L.c = n then ReluLayer.outDim L.m rest else n

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

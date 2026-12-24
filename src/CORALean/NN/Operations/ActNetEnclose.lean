module

public import CORALean.NN.Operations.ActKindRelaxation
public import CORALean.NN.Operations.ActNetLayerNet

@[expose] public section

/-!
# The zonotope enclosure of a chain with an activation per layer

CORA.cpp's `ZonoNet::forward`, layer by layer: `W x + b`, then the activation's line at the
interval of the set, a generator per neuron for its error. The line is the ReLU's chord, or the one
of the sigmoid or tanh by the secant (CORA.cpp's `poly_method` `bounds`, the margin `16 eps`).

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `Z` – the input set

## Output
* the zonotope of the last output
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.enclose {n k : ℕ} (N : ActNet 𝕋 n k) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 k) :=
  match N with
  | .nil => Z
  | .layer W b act rest => rest.enclose
      ((ActNet.layerNet W b act.relaxation).evaluateGraph Z).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Definitions.ActNet
public import CORALean.NN.Layers.Operations.ReluRelaxation
public import CORALean.NN.Layers.Operations.ReluSlope
public import CORALean.NN.Layers.Operations.SigmoidSecantRelaxation
public import CORALean.NN.Layers.Operations.TanhSecantRelaxation
public import CORALean.Global.Float.HalfPow

@[expose] public section

/-!
# The relaxation of a layer's activation

The line that a chain with an activation per layer puts through each neuron: the ReLU's chord, or
the one of the sigmoid or tanh by the secant (CORA.cpp's `poly_method` `bounds`, the margin
`16 eps`). The identity has none.

## Inputs
* none

## Output
* its relaxation, none for the identity
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ActKind.relaxation : ActKind → Option (Relaxation 𝕋)
  | .identity => none
  | .relu => some (reluRelaxation reluSlope)
  | .sigmoid k => some (sigmoidSecantRelaxation k (halfPow 48 one))
  | .tanh k => some (tanhSecantRelaxation k (halfPow 48 one))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

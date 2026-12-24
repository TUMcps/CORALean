module

public import CORALean.NN.Operations.CrownRowThroughProduct
public import CORALean.NN.Operations.CrownRowThroughSoftmax

@[expose] public section

/-!
# The backward pass through a chain of every kind of layer

CORA.cpp's `priv_backward_lower` layer by layer: `CrownNet.backwardRow` for maps and activations,
`CrownRow.throughProduct` and `CrownRow.throughSoftmax`. The slopes are listed from the first layer
on: one entry for an activation, the shares `mix` and `side` for a product, two unused ones for a
softmax. An empty entry stands for the lines without steps.

## Inputs
* none

## Output
* the row on the inputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.backwardRow : {n k : ℕ} → CrownChain 𝕋 n k → List (Array 𝕋) →
    CrownRow 𝕋 k → CrownRow 𝕋 n
  | _, _, .nil, _, ρ => ρ
  | _, _, .linear W b rest, α, ρ => (CrownNet.linear W b .nil).backwardRow (rest.backwardRow α ρ)
  | _, _, .act p R l u rest, α, ρ =>
    (CrownNet.actLayer p R l u (α.headD #[])).backwardRow (rest.backwardRow α.tail ρ)
  | _, _, .product l u m bl bu w rest, α, ρ =>
    (rest.backwardRow (α.drop 2) ρ).throughProduct l u m bl bu w (α.headD #[]) (α.tail.headD #[])
  | _, _, .softmax S rest, α, ρ => (rest.backwardRow (α.drop 2) ρ).throughSoftmax S

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

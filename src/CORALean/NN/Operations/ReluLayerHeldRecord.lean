module

public import CORALean.NN.Operations.ReluLayerRecord
public import CORALean.NN.Theorems.ReluLayerHoldOutDim

@[expose] public section

/-!
# `ReluLayer.heldRecord`: the record of the forward pass on remembered sides

`ReluLayer.record` of the chain `ReluLayer.hold`: the network with bounds and lines that hold at the
inputs of `Z` on the sides `σ` (`ReluLayer.heldRecord_traces`), for CROWN's bound of a box that
remembers splits.

## Inputs
* `n` – the inputs
* `L` – the layers
* `σ` – the sides of neurons remembered
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `Z` – the input set

## Output
* the record of the forward pass
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.heldRecord (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (s : List (GraphSlots 𝕋)) (Z : Zonotope (Vec 𝕋 n)) :
    CrownNet 𝕋 n (ReluLayer.outDim n L) :=
  cast (by rw [ReluLayer.hold_outDim]) (ReluLayer.record n (ReluLayer.hold L σ) s Z)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

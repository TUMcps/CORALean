module

public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Theorems.ReluLayerHoldOutDim

@[expose] public section

/-!
# `ReluLayer.heldChain`: the enclosure on remembered sides

`ReluLayer.encloseChain` of the chain `ReluLayer.hold`: an enclosure of the network at the inputs of
`Z` on the sides `σ` (`ReluLayer.heldChain_enclosesSharing`).

## Inputs
* `n` – the inputs
* `L` – the layers
* `σ` – the sides of neurons remembered
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `α` – the slopes of crossing neurons, one entry per ReLU layer, the chords where absent
* `Z` – the input set

## Output
* the zonotope of the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.heldChain (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (s : List (GraphSlots 𝕋)) (α : List (Array 𝕋)) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 (ReluLayer.outDim n L)) :=
  cast (by rw [ReluLayer.hold_outDim]) (ReluLayer.encloseChain n (ReluLayer.hold L σ) s α Z)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

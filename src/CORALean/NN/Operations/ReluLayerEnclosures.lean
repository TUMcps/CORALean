module

public import CORALean.NN.Operations.ReluLayerEncloseChain
public import CORALean.NN.Definitions.SetBasedNetEnclosures

@[expose] public section

/-!
# The enclosures of a ReLU chain in a run

`ReluLayer.encloseChain` with a generator for some input dimensions and some neurons' errors, in the
check and, by the box, for open sets. Any choice encloses (`ReluLayer.enclosures_encloses`).

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there, one entry per ReLU layer
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there, from the box's center

## Output
* the enclosures of the chain
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.enclosures (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋)) :
    SetBasedNet.Enclosures 𝕋 n (ReluLayer.outDim n L) where
  gens := gens
  enclose := ReluLayer.encloseChain n L slots []
  openGens := openGens
  openEnclose := fun x => ReluLayer.encloseChain n L (openSlots x) []

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

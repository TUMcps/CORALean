module

public import CORALean.NN.Operations.ReluLayerHeldChain
public import CORALean.NN.Operations.ReluLayerReluRows
public import CORALean.NN.Operations.ReluLayerSideRow
public import CORALean.NN.Definitions.SetBasedNetEnclosures

@[expose] public section

/-!
# The enclosures of a ReLU chain in a run

`ReluLayer.encloseChain` with a generator for some input dimensions and some neurons' errors, in the
check and, by the box, for open sets, whose factors get the ReLU rows of some neurons, on the chain
with the neurons held whose sides a box remembers (`ReluLayer.hold`). Any choice encloses
(`ReluLayer.enclosures_encloses`).

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there, one entry per ReLU layer
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there, from the box's center
* `openNeurons` – the neurons with ReLU rows there, from the batch, the position and the box
* `splits` – the splits of an open box

## Output
* the enclosures of the chain
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.enclosures (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋))
    (openNeurons : ℕ → ℕ → Vector 𝕋 n → Zonotope (Vec 𝕋 n) → List (ℕ × ℕ))
    (splits : SetBasedNet.SplitChoice 𝕋 n (ReluLayer.outDim n L)) :
    SetBasedNet.Enclosures 𝕋 n (ReluLayer.outDim n L) where
  gens := gens
  enclose := fun σ => ReluLayer.heldChain n L σ slots []
  openGens := openGens
  openEnclose := fun x σ => ReluLayer.heldChain n L σ (openSlots x) []
  openRows := fun i j x σ Z =>
    ReluLayer.reluRows n (ReluLayer.hold L σ) (openSlots x) (openNeurons i j x Z) Z
  sideRow := fun x σ Z => ReluLayer.sideRow n (ReluLayer.hold L σ) (openSlots x) Z
  splits := splits

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

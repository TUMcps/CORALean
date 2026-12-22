module

public import CORALean.NN.Operations.ReluLayerEnclosures
public import CORALean.NN.Theorems.ReluLayerEncloseChainEnclosesSharing

@[expose] public section

/-!
# A ReLU chain's enclosures enclose it, whatever gets a generator

## Inputs
* `n` – the inputs
* `L` – the layers
* `gens` – the input dimensions with a generator in the check
* `slots` – the neurons whose errors get a generator there
* `openGens` – the input dimensions with a generator in an open box
* `openSlots` – the neurons there

## Hypotheses
* none

## Conclusion
* every zonotope of the run encloses the real network, sharing the input's weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.enclosures_encloses (n : ℕ) (L : List (ReluLayer 𝕋)) (gens : List (Fin n))
    (slots : List (GraphSlots 𝕋)) (openGens : Vector 𝕋 n → Vector 𝕋 n → List (Fin n))
    (openSlots : Vector 𝕋 n → List (GraphSlots 𝕋)) :
    (ReluLayer.enclosures n L gens slots openGens openSlots).Encloses (ReluLayer.chainReal n L) :=
  ⟨ReluLayer.encloseChain_enclosesSharing n L slots [],
    fun x => ReluLayer.encloseChain_enclosesSharing n L (openSlots x) []⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

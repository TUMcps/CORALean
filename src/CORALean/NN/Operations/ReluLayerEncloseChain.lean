module

public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.ReluLayerOutDim

@[expose] public section

/-!
# The zonotope enclosure of the layers `{W, b, relu}`, layer by layer

What the oracle's `neuralNetwork.verifyZonotack` encloses its chain with: CORA.cpp's
`ZonoNet::forward`, layer by layer (`ReluLayer.encloseLayer`), at the chords' slopes (`α = []`) or
at given ones. A layer whose columns do not match the outputs before ends the chain there, as
`ReluLayer.outDim` does.

## Inputs
* `n` – the inputs
* `L` – the layers
* `s` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `α` – the slopes of the crossing neurons, one entry per ReLU layer; the chords where it ends
* `Z` – the input set

## Output
* the zonotope of the last output
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.encloseChain (n : ℕ) (L : List (ReluLayer 𝕋)) (s : List (GraphSlots 𝕋))
    (α : List (Array 𝕋)) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 (ReluLayer.outDim n L)) :=
  match L with
  | [] => Z
  | L :: rest =>
    if h : L.c = n then
      cast (by rw [ReluLayer.outDim, if_pos h]) (ReluLayer.encloseChain L.m rest
        (if L.relu then s.tail else s) (if L.relu then α.tail else α)
        (L.encloseLayer (s.headD .all) (α.headD #[]) (h ▸ Z)))
    else cast (by rw [ReluLayer.outDim, if_neg h]) Z

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

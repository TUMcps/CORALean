module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.NN.Layers.Operations.ReluRelaxation
public import CORALean.NN.Layers.Operations.ReluSlope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The zonotope enclosure of the layers `{W, b, relu}`, layer by layer

What the oracle's `neuralNetwork.verifyZonotack` encloses its chain with: each layer, a one-layer
graph network run by `GraphNet.evaluateGraph` (CORA.cpp's `ZonoNet::forward`), `W x + b`, then
for a ReLU CORALean's line at the bounds of the set (`reluRelaxation reluSlope`), its errors one
generator per neuron; the result stored as vectors before the next layer. A layer whose columns do
not match the outputs before ends the chain there, as `ReluLayer.outDim` does.

## Inputs
* `n` – the inputs
* `L` – the layers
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


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The layer as a graph layer after its input: `W x + b`, then the ReLU line where `relu`. -/
@[step_of ReluLayer.encloseChain]
def ReluLayer.step_graphLayer (L : ReluLayer 𝕋) : GraphLayer 𝕋 [L.c] L.m :=
  ⟨⟨0, Nat.zero_lt_one⟩, L.W, L.b, [],
    if L.relu then .elementwise (reluRelaxation reluSlope) true else .identity⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.encloseChain (n : ℕ) (L : List (ReluLayer 𝕋)) (Z : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 (ReluLayer.outDim n L)) :=
  match L with
  | [] => Z
  | L :: rest =>
    if h : L.c = n then
      cast (by rw [ReluLayer.outDim, if_pos h]) (ReluLayer.encloseChain L.m rest
        ((GraphNet.layer (ReluLayer.step_graphLayer L) .done).evaluateGraph (h ▸ Z)).materialise)
    else cast (by rw [ReluLayer.outDim, if_neg h]) Z

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

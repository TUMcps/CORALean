module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Operations.EvaluateGraph
public import CORALean.NN.Operations.GraphSlotsCarry
public import CORALean.NN.Layers.Operations.ReluRelaxationUnless
public import CORALean.NN.Layers.Operations.ReluSlope
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The zonotope enclosure of one layer `{W, b, relu}`

One layer of CORA.cpp's `ZonoNet::forward`, as a one-layer graph network: `W x + b`, then for a ReLU
the line at the bounds of the set, its errors generators as `s` says. A crossing neuron's slope is
`α`'s entry where there is one (CORA.cpp's `aux_alpha_line`, an optimized slope), else the chord's.
Any slope is sound: `reluRelaxation` clamps it into `[0, 1]`.

## Inputs
* `L` – the layer
* `s` – the neurons whose errors get a generator
* `α` – the slopes of its crossing neurons, `#[]` for the chords
* `Z` – the input set

## Output
* the zonotope of the layer's outputs
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The slope of a neuron with the bounds `l`, `u`: `a` where it crosses zero, if there is one. -/
@[step_of ReluLayer.encloseLayer]
def ReluLayer.step_slope (a : Option 𝕋) (l u : 𝕋) : 𝕋 :=
  match a with
  | some a => if le u zero then zero else if le zero l then one else a
  | none => reluSlope l u

/-- The layer as a graph layer after its input: `W x + b`, then the ReLU lines where `relu`. -/
@[step_of ReluLayer.encloseLayer]
def ReluLayer.step_graphLayer (L : ReluLayer 𝕋) (s : GraphSlots 𝕋) (α : Array 𝕋) :
    GraphLayer 𝕋 [L.c] L.m :=
  ⟨⟨0, Nat.zero_lt_one⟩, L.W, L.b, [], if L.relu then
    .elementwise (fun i => reluRelaxationUnless (L.pass i) (ReluLayer.step_slope α[i.val]?))
      (s.carry L.pass) else .identity⟩


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.encloseLayer (L : ReluLayer 𝕋) (s : GraphSlots 𝕋) (α : Array 𝕋)
    (Z : Zonotope (Vec 𝕋 L.c)) :
    Zonotope (Vec 𝕋 L.m) :=
  ((GraphNet.layer (ReluLayer.step_graphLayer L s α) .done).evaluateGraph Z).materialise

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

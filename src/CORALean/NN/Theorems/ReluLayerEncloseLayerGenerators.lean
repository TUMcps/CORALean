module

public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Theorems.GraphNetRunLinearGenerators

@[expose] public section

/-!
# The set before a layer's ReLU has the generators of the layer's input

## Inputs
* `L` – the layer
* `s` – the neurons whose errors get a generator
* `α` – the slopes
* `X` – the input set

## Hypotheses
* `hr` – `L` has no ReLU

## Conclusion
* the output set of `L` has as many generators as `X`
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.encloseLayer_linear_h (L : ReluLayer 𝕋) (s : GraphSlots 𝕋) (α : Array 𝕋)
    (X : Zonotope (Vec 𝕋 L.c)) (hr : L.relu = false) :
    (L.encloseLayer s α X).h = X.h := by
  rw [ReluLayer.encloseLayer, Zonotope.materialise_eq]
  exact GraphNet.run_linear_h _ X (by simp [ReluLayer.step_graphLayer, hr]) rfl

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

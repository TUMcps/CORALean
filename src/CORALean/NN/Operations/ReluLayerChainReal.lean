module

public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.ReluLayerOutDim
public import CORALean.NN.Layers.Definitions.ReluUnless
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# The real network of the layers `{W, b, relu}`

The layers, each reading the outputs of the one before (`n` inputs first), read as a real network:
per layer `W x + b`, its weights and bias read as reals, then `relu` where the layer has one, but
for the entries that it carries on. A
layer whose columns do not match the outputs before ends the chain there, as `ReluLayer.outDim`
does; the oracle's parser never builds one.

## Inputs
* `n` – the inputs
* `L` – the layers
* `x` – a point of the input space

## Output
* the output of the real network
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ReluLayer.chainReal (n : ℕ) (L : List (ReluLayer 𝕋)) (x : Vec ℝ n) :
    Vec ℝ (ReluLayer.outDim n L) :=
  match L with
  | [] => x
  | L :: rest =>
    if h : L.c = n then
      -- `W x + b`, then `relu` where the layer has one
      let v : Vec ℝ L.m := fun i => ∑ j, toReal (L.W i j) * (h ▸ x : Vec ℝ L.c) j + toReal (L.b i)
      cast (by rw [ReluLayer.outDim, if_pos h])
        (ReluLayer.chainReal L.m rest (if L.relu then
          fun i => Real.reluUnless (L.pass i) (v i) else v))
    else cast (by rw [ReluLayer.outDim, if_neg h]) x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

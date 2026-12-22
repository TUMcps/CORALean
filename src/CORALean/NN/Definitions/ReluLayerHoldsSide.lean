module

public import CORALean.NN.Definitions.SetBasedNetSplit
public import CORALean.NN.Operations.ReluLayerChainReal

@[expose] public section

/-!
# `ReluLayer.HoldsSide`: an input on a side of a neuron

Whether the input of a ReLU neuron is on a side of zero, at a point of the network's input space. A
neuron that the layer does not have, or carries on, holds on both sides: nothing is said of it.

## Inputs
* `n` – the inputs
* `L` – the layers
* `a` – the side: the ReLU layer, the neuron, whether at least zero
* `z` – a point of the input space

## Output
* whether `z` is on the side
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluLayer.HoldsSide (n : ℕ) (L : List (ReluLayer 𝕋)) (a : SetBasedNet.Side) (z : Vec ℝ n) :
    Prop :=
  match L with
  | [] => True
  | L :: rest =>
    if h : L.c = n then
      -- the neurons' inputs, then the values of the layers after them
      let v : Vec ℝ L.m := fun i => ∑ j, toReal (L.W i j) * (h ▸ z : Vec ℝ L.c) j + toReal (L.b i)
      if L.relu then
        if a.1 = 0 then ∀ hi : a.2.1 < L.m, L.pass ⟨a.2.1, hi⟩ = false →
          if a.2.2 then 0 ≤ v ⟨a.2.1, hi⟩ else v ⟨a.2.1, hi⟩ ≤ 0
        else ReluLayer.HoldsSide L.m rest (a.1 - 1, a.2) fun i => Real.reluUnless (L.pass i) (v i)
      else ReluLayer.HoldsSide L.m rest a v
    else True

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Layers.Definitions.Relu

@[expose] public section

/-!
# ReLU at the neurons of a layer that are not carried on

A layer of a network with skip connections stands beside the outputs that a later layer still reads.
These go through unchanged, the layer's own neurons through the ReLU.

## Inputs
* `p` – whether the neuron is carried on
* `t` – its input

## Output
* the input itself where it is carried on, else its ReLU
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def reluUnless (p : Bool) (t : ℝ) : ℝ := if p then t else relu t

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

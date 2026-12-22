module

public import CORALean.NN.Layers.Operations.CrownReluLines

@[expose] public section

/-!
# CROWN's lines of a neuron that goes through a ReLU or is carried on

A neuron that is carried on for a later layer (a skip connection) is its own line, below and above;
the others have the two lines of `crownReluLines`.

## Inputs
* `p` – whether the neuron is carried on
* `alpha` – the optimized lower slope, if any
* `l` – lower bound of the input
* `u` – upper bound of the input

## Output
* the lower slope and offset, then the upper slope and offset
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def crownNeuronLines (p : Bool) (alpha : Option 𝕋) (l u : 𝕋) : 𝕋 × 𝕋 × 𝕋 × 𝕋 :=
  if p then (one, zero, one, zero) else crownReluLines alpha l u

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Layers.Operations.ReluRelaxation

@[expose] public section

/-!
# The relaxation of a neuron that goes through a ReLU or is carried on

A neuron that is carried on for a later layer (a skip connection) is the line of slope one, without
an error; the others have the ReLU's relaxation at the slope chosen.

## Inputs
* `p` – whether the neuron is carried on
* `lam` – slope choice for each box

## Output
* the relaxation of the neuron
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def reluRelaxationUnless (p : Bool) (lam : 𝕋 → 𝕋 → 𝕋) : Relaxation 𝕋 :=
  if p then ⟨fun _ _ => one, fun _ _ => zero, fun _ _ => zero⟩ else reluRelaxation lam

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

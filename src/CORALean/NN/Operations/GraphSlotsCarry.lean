module

public import CORALean.NN.Definitions.GraphSlots
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# The error slots of a layer that carries earlier outputs on

A neuron that is carried on for a later layer has no error, so the slots are those of the layer's
own neurons, as in CORA.cpp, whose layers hold nothing else.

## Inputs
* `m` – the neurons of the layer
* `p` – the neurons carried on
* `s` – the slots

## Output
* the slots without the neurons carried on
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphSlots.carry {m : ℕ} (p : Fin m → Bool) (s : GraphSlots 𝕋) : GraphSlots 𝕋 :=
  if (List.finRange m).any p then .leaving (Array.ofFn p) s else s

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

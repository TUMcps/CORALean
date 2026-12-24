module

public import CORALean.NN.Operations.CrownNetBestBound
public import CORALean.NN.Operations.CrownNetWithNode
public import CORALean.NN.Operations.CrownNetStartSlopes
public import CORALean.NN.Operations.CrownBackwardBoundFloat

@[expose] public section

/-!
# CROWN's lower bound at its best slopes

The best of a row's bounds over the steps of the ascent on the lower slopes, CROWN's own slopes
first: CORA.cpp's `priv_backward_alpha`, and `aux_optimized` of its bounds of the layers' inputs.
Every step's bound holds (`CrownNet.alphaBound_le`).

## Inputs
* `F` – the chain
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the number of steps
* `step` – Adam's step

## Output
* the row's lower bound
-/

-- Authors:       Claude Opus 5.6, Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.alphaBound (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : 𝕋 :=
  CrownNet.bestBound (fun α => F.withNode [] α []) F.startSlopes Λ x r o steps step

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

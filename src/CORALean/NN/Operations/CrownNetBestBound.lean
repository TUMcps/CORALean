module

public import CORALean.NN.Operations.CrownNetAlphaSlopes
public import CORALean.NN.Operations.CrownBackwardBoundFloat

@[expose] public section

/-!
# The best of CROWN's bounds over an ascent of the slopes

CORA.cpp's `priv_backward_alpha`: the backward bound of the chain at CROWN's slopes and at those of
every step of the ascent (`CrownNet.alphaSlopes`), the largest of all.

## Inputs
* `make` – the chain at slopes per activation layer, none for CROWN's
* `start` – the slopes before the first step
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step

## Output
* the best lower bound of `Λ y` over the box
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.bestBound (make : List (Array 𝕋) → CrownNet 𝕋 n k) (start : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : 𝕋 :=
  (CrownNet.alphaSlopes make start Λ x r o steps step).foldl
    (fun best α => maximum best ((make α).backwardBound Λ x r)) ((make []).backwardBound Λ x r)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

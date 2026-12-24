module

public import CORALean.NN.Operations.CrownChainBackwardBound
public import CORALean.NN.Operations.CrownChainGradient
public import CORALean.NN.Operations.CrownChainStartSlopes
public import CORALean.NN.Operations.SetBasedNetSlopeAscent

@[expose] public section

/-!
# The best backward bound of a chain along an ascent

CORA.cpp's `aux_optimized` of `priv_crown_bounds` for one row: the largest bound at the slopes of
the start and after every step.

## Inputs
* `F` – the chain
* `products` – the share of McCormick's planes to start with, none for the operands' lines alone
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent, for none the bound without slopes
* `step` – Adam's step

## Output
* the best bound
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.bestBound (F : CrownChain 𝕋 n k) (products : Option 𝕋) (Λ : Vec 𝕋 k)
    (x r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) : 𝕋 :=
  if steps = 0 then F.backwardBound [] Λ x r else
  let start := F.startSlopes products
  (SetBasedNet.slopeAscent (fun α => F.gradient α Λ x r) start o steps step).foldl
    (fun best α => maximum best (F.backwardBound α Λ x r)) (F.backwardBound start Λ x r)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

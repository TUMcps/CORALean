module

public import CORALean.NN.Operations.CrownChainBackwardRow
public import CORALean.NN.Operations.CrownRowBoxBound

@[expose] public section

/-!
# The backward bound of a chain of every kind of layer

CORA.cpp's `priv_backward_lower` with its value over the input box, from the row `Λ`, which has no
gap.

## Inputs
* `F` – the chain
* `α` – the slopes (`CrownChain.backwardRow`)
* `Λ` – the row on the outputs
* `x₀` – the box's center
* `r` – the box's radius

## Output
* a lower bound of the row on the outputs over the box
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

def CrownChain.backwardBound (F : CrownChain 𝕋 n k) (α : List (Array 𝕋)) (Λ : Vec 𝕋 k)
    (x₀ r : Vec 𝕋 n) : 𝕋 :=
  -- the pass starts without a gap and without a constant
  let start : CrownRow 𝕋 k :=
    { row := Λ
      gap := fun _ => zero
      const := zero
      slack := zero }
  (F.backwardRow α start).boxBound x₀ r

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

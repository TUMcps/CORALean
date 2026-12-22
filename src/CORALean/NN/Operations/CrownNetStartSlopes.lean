module

public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# CROWN's lower slopes of a recorded ReLU chain

Where the ascents of CORA.cpp start: `1` where `u > -l`, else `0`, as `crownReluLines` without a
given slope.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain

## Output
* the slopes, one entry per ReLU layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.startSlopes {n k : ℕ} (F : CrownNet 𝕋 n k) : List (Array 𝕋) :=
  match F with
  | .nil => []
  | .linear _ _ rest => rest.startSlopes
  | .act _ l u _ _ _ _ rest =>
    (Array.ofFn fun i => if ltStrict (neg (l i)) (u i) then one else zero) :: rest.startSlopes
  | .split _ rest => rest.startSlopes

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# The interaction matrix of the blocks

CORA.cpp's `convert_interaction_matrix`: the blocks `(Uf, Ul, Nf, Nl)` as a matrix with the state
before the input on both sides.

## Inputs
* `Uf` – number of inputs of the follower
* `Ul` – number of inputs of the leader
* `Nf` – number of states of the follower
* `Nl` – number of states of the leader
* `blocks` – one entry per input and state pair

## Output
* the matrix of the blocks
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Row `r` is state `r / Uf` and input `r % Uf`, the columns alike. -/
def Road.convertInteractionMatrix {Uf Ul Nf Nl : ℕ}
    (blocks : Fin Uf → Fin Ul → Fin Nf → Fin Nl → 𝕋) :
    Fin (Nf * Uf) → Fin (Nl * Ul) → 𝕋 :=
  fun r c => blocks r.modNat c.modNat r.divNat c.divNat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

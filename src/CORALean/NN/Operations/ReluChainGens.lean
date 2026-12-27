module

public import CORALean.NN.Definitions.ReluChain
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The generators of a ReLU chain's enclosure

Every ReLU layer adds one generator for each neuron that it does not carry on
(`ReluChain.errors`).

## Inputs
* none

## Output
* the number of generators of the output set, from that of the input set
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {S : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluChain.gens : ∀ {n k : ℕ}, ReluChain S n k → ℕ → ℕ
  | _, _, .nil, q => q
  | _, _, .linear _ _ rest, q => rest.gens q
  | _, _, .relu pass rest, q => rest.gens (q + (ReluChain.errors pass).length)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

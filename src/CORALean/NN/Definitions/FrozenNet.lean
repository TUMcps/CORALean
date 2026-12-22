module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Definitions.FactorNeuron
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# `FrozenNet`: one zonotope of a chain, with the affine forms of its crossing neurons

The root set of CORA.cpp's `refinement_method` `"relu-bab"`: the chain at the bounds of its last
forward pass, the zonotope of the outputs, and per ReLU layer the crossing neurons over the factors
of that zonotope (`none`: the neuron does not cross, or is carried on). The branch and bound on it
never propagates again.

## Inputs
* `𝕋` – the dtype
* `n` – the inputs
* `k` – the outputs

## Output
* the type of a frozen chain
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- ========================================  MAIN TYPE  ========================================= --

/-- A recorded chain with one zonotope of its outputs and its crossing neurons over the factors. -/
structure FrozenNet (𝕋 : Type) [FloatOps 𝕋] (n k : ℕ) where
  /-- The chain at the bounds of the pass, with CROWN's lines there. -/
  net : CrownNet 𝕋 n k
  /-- The zonotope of the outputs. -/
  set : Zonotope (Vec 𝕋 k)
  /-- Per ReLU layer its crossing neurons over the factors of `set`. -/
  neurons : List (Array (Option (FactorNeuron 𝕋)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

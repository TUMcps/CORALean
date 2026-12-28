module

public import CORALean.NN.Definitions.Basic
public import CORALean.NN.Operations.InputOrderBy
public import CORALean.NN.Operations.Sensitivity

@[expose] public section

/-!
# `getInputNeuronOrder`

CORA's ranking of the input neurons, as a list of 0-based neuron indices (CORA's are 1-based):
* `inOrder`: the neurons in their own order;
* `snake`: the inward spiral over the `h × w` image, laid out column by column as MATLAB's
`reshape` does (`snakeOrder`); CORA requires `inputSize` here, and without it the order is empty;
* `sensitivity`: the least sensitive neuron first, the sensitivity being the mean over the outputs
of the absolute entries of `calcSensitivity` and, given `inputSize = (h, w, c)`, the mean over the
`c` channels, so only `h * w` neurons are ranked. The sort is stable, as MATLAB's.

## Inputs
* `n` – input width
* `m` – output width
* `c` – network chain
* `method` – ranking method
* `x` – input point
* `inputSize` – image size, if given

## Output
* input neuron indices in ranked order
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       03-October-2026
-- Last update:   28-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Classical


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def getInputNeuronOrder {n m : ℕ} (c : Chain n m) (method : InputOrderMethod)
    (x : Vec ℝ n) (inputSize : Option (ℕ × ℕ × ℕ)) : List ℕ :=
  inputOrderBy (c.sensitivity x) method inputSize

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

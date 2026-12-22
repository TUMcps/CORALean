module

public import CORALean.NN.Definitions.IntervalChainFloat
public import CORALean.NN.Definitions.ReluLayerFloat
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The interval chain of a ReLU network

The layers `{W, b, relu}`, each reading the outputs of the one before (`n` inputs first), as a
`Float.IntervalChain`: `linear W b`, then for a ReLU its box image `[max(l, 0), max(u, 0)]` and
its derivative's box `reluDerEnclosure` (`1` only above a certified positive lower bound, `0` only
below a certified nonpositive upper bound). A layer whose columns do not match the outputs before
ends the chain there; the oracle's parser never builds one. It is about chains: a neuron carried on
(`ReluLayer.pass`) is read as a ReLU.

## Inputs
* `n` – the inputs

## Output
* the chain of a list of layers, and its output width
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The chain of the layers `L` from `n` inputs on, with its output width. -/
def IntervalChain.ofReluLayers (n : ℕ) : List (ReluLayer 𝕋) → Σ k, IntervalChain 𝕋 n k
  | [] => ⟨n, .nil⟩
  | L :: rest =>
    if h : L.c = n then
      let tail := IntervalChain.ofReluLayers L.m rest
      ⟨tail.1, .linear (h ▸ L.W) L.b
        (if L.relu then .act reluBoxEnclosure reluDerEnclosure tail.2 else tail.2)⟩
    else ⟨n, .nil⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

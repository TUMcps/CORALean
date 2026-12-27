module

public import CORALean.NN.Definitions.ReluChain
public import CORALean.NN.Definitions.ReluLayerFloat

@[expose] public section

/-!
# The ReLU chain of the layers `{W, b, relu}`

Per layer `linear W b`, then the ReLU where it has one, with the entries that it carries on. A layer
whose columns do not match the outputs before ends the chain there, as in `ReluLayer.encloseChain`.

## Inputs
* `n` – the inputs
* `L` – the layers

## Output
* the output width and the chain
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ReluChain.ofReluLayers (n : ℕ) (L : List (ReluLayer 𝕋)) : Σ k, ReluChain 𝕋 n k :=
  match L with
  | [] => ⟨n, .nil⟩
  | L :: rest =>
    if h : L.c = n then
      let tail := ReluChain.ofReluLayers L.m rest
      ⟨tail.1, .linear (h ▸ L.W) L.b (if L.relu then .relu L.pass tail.2 else tail.2)⟩
    else ⟨n, .nil⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

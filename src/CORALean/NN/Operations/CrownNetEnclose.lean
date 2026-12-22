module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Operations.CrownNetEncloseAct
public import CORALean.NN.Operations.ReluLayerEncloseLayer
public import CORALean.NN.Operations.GraphSlotsErrors

@[expose] public section

/-!
# The zonotope of a recorded ReLU chain at its bounds

CORA.cpp's `ZonoNet::forward` with given bounds: the forward pass of a chain whose ReLU lines are
taken at the zonotope's interval cut by the bounds of the record, where the cut is not empty.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the recorded chain, its activations ReLUs
* `s` – the neurons whose errors get a generator, one entry per ReLU layer; all where it ends
* `Z` – the set of the inputs

## Output
* the zonotope of the outputs
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.enclose {n k : ℕ} (F : CrownNet 𝕋 n k) (s : List (GraphSlots 𝕋))
    (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 k) :=
  match F with
  | .nil => Z
  | .linear W b rest => rest.enclose s
    (ReluLayer.encloseLayer ⟨_, _, W, b, false, fun _ => false⟩ .all #[] Z)
  | .split _ rest => rest.enclose s Z
  | .act p l u _ _ _ _ rest => rest.enclose s.tail (CrownNet.encloseAct p l u (s.headD .all) Z).2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

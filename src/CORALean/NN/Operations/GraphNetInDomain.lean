module

public import CORALean.NN.Operations.GraphNetRun

@[expose] public section

/-!
# Whether a run of a graph network stayed where its relaxations are sound

A relaxation of `exp` or `1 / x` is sound only on the boxes of its domain (`GraphAct`'s `dom`).

## Inputs
* `n` – the input dimension
* `k` – the output dimension
* `net` – the network after its input
* `X` – the input set

## Output
* whether every layer's box lay in its domain
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphNet.inDomain
    [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
    {n k : ℕ}
    (net : GraphNet 𝕋 [n] k)
    (X : Zonotope (Vec 𝕋 n)) :
    Bool :=
  (net.run X).2

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

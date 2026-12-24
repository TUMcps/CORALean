module

public import CORALean.NN.Operations.GraphNetRun

@[expose] public section

/-!
# `GraphNet.evaluateGraph`

The last output's zonotope of `GraphNet.run`, CORA.cpp's `ZonoNet::forward`. Sound by
`GraphNet.evaluateGraph_encloses` where the run stayed in its domain (`GraphNet.inDomain`).

## Inputs
* `n` – the input dimension
* `k` – the output dimension
* `net` – the network after its input
* `X` – the input set

## Output
* the zonotope of the last output
-/

-- Authors:       Claude Opus 5.5, Claude Sonnet 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def GraphNet.evaluateGraph
    [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
    {n k : ℕ}
    (net : GraphNet 𝕋 [n] k)
    (X : Zonotope (Vec 𝕋 n)) :
    Zonotope (Vec 𝕋 k) :=
  (net.run X).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

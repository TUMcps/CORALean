module

public import CORALean.NN.Definitions.SetBasedNetEnclosures
public import CORALean.NN.Operations.ActNetEnclose

@[expose] public section

/-!
# The enclosures of a chain with an activation per layer for `SetBasedNet.verify`

The zonotope of `ActNet.enclose` in the check and on the open boxes, with no rows on the factors and
no side of a neuron: the splits are of the input only.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `N` – the chain
* `gens` – the input dimensions with a generator
* `splits` – the splits of an open box

## Output
* the enclosures of a run
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.enclosures {n k : ℕ} (N : ActNet 𝕋 n k) (gens : List (Fin n))
    (splits : SetBasedNet.SplitChoice 𝕋 n k) : SetBasedNet.Enclosures 𝕋 n k where
  gens := gens
  enclose := fun _ => N.enclose
  openGens := fun _ _ => gens
  openEnclose := fun _ _ => N.enclose
  openRows := fun _ _ _ _ _ => []
  sideRow := fun _ _ _ _ => (#[], zero)
  splits := splits

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

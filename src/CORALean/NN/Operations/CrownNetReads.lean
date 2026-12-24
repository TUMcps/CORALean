module

public import CORALean.Global.Float.Interfaces
public import CORALean.NN.Definitions.CrownNetFloat

@[expose] public section

/-!
# The receptive field of some outputs of a chain

The slots that a window for some outputs needs (`CrownNet.window`): per linear layer the inputs
that a row of these slots reads with a weight other than zero, and the same slots through an
activation or a split. CORA.cpp reads them off the convolutions' patches (`conv_reads`); here the
zero pattern of the matrices gives them, in ascending order.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain
* `T` – slots of the outputs

## Output
* slots of the inputs, and of the outputs of every linear layer
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.reads {n k : ℕ} (F : CrownNet 𝕋 n k) (T : Array (Option ℕ)) :
    Array (Option ℕ) × List (Array (Option ℕ)) :=
  match F with
  | .nil => (T, [])
  | .linear (m := m) W _ rest =>
    let (J, O) := rest.reads T
    -- the inputs that a slot's row reads
    let rows := J.toList.filterMap id
    let I := (List.finRange n).filter fun j => rows.any fun r =>
      if h : r < m then !(le (W ⟨r, h⟩ j) zero && le zero (W ⟨r, h⟩ j)) else false
    ((I.map fun j => some j.val).toArray, J :: O)
  | .act _ _ _ _ _ _ _ rest => rest.reads T
  | .split _ rest => rest.reads T

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

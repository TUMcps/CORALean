module

public import CORALean.NN.Operations.Basic
public import CORALean.NN.Operations.CrownNetSweepBack

@[expose] public section

/-!
# The gradients of CROWN's backward bound

The reverse of CORA.cpp's `priv_backward_lower`: the row back to the inputs, the corner of the box
where the bound is attained, and the corner forward through the lines that the row reads. The
derivative in a crossing neuron's lower slope is its input there times the positive part of its row
entry, that in a split's multiplier its input there times the split's sign. Only tuning and
branching: no bound rests on it.

## Inputs
* `F` – the chain
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius

## Output
* the corner, and per ReLU layer the gradient of the lower slopes, the layer's input at the corner
  and the loss of the upper lines' offsets
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n k : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownNet.sweep (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) :
    Vector 𝕋 n × List (Array 𝕋 × Array 𝕋 × Array 𝕋) :=
  -- the row on the inputs, its corner, and the corner through the layers
  let (μ, forward) := F.sweepBack (Vector.ofFn Λ, fun _ => [])
  let corner := boxCorner μ x r
  (corner, forward corner)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

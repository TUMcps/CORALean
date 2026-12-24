module

public import CORALean.NN.Operations.EvaluateGraph

@[expose] public section

/-!
# One layer of a chain as a graph network

`W x + b` and the line `R` on every neuron with a generator for its error, the layer that
`GraphNet.evaluateGraph` encloses; without `R`, the values before the activation.

## Inputs
* `n` – the inputs of the layer
* `m` – its neurons
* `W` – the weights
* `b` – the offsets
* `R` – the relaxation of the activation, none for the identity

## Output
* the graph network of this layer
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ActNet.layerNet {n m : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (R : Option (Relaxation 𝕋)) :
    GraphNet 𝕋 [n] m :=
  .layer ⟨⟨0, Nat.zero_lt_one⟩, W, b, [],
    R.elim .identity fun R => .elementwise (fun _ => R) .all⟩ .done

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

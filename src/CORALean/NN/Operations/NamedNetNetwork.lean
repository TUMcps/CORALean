module

public import CORALean.NN.Operations.NamedActReal

@[expose] public section

/-!
# The real network of a graph network with named activations

The weights and biases read as reals, the activations the functions of their names.

## Inputs
* `Γ` – the dimensions of the outputs before
* `k` – the dimension of the last output
* `G` – the network in floats

## Output
* the network over the reals
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The network over the reals. -/
noncomputable def NamedNet.network {Γ : List ℕ} {k : ℕ} (G : NamedNet 𝕋 Γ k) : Real.GraphNet Γ k :=
  match G with
  | .done => .done
  | .layer L rest => .layer
      { src := L.src
        W := toRealMat L.W
        b := toRealVec L.b
        residuals := L.residuals.map fun r => ⟨r.src, toRealMat r.R⟩
        act := L.act.real } rest.network

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

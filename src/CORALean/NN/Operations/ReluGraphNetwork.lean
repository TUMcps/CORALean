module

public import CORALean.NN.Definitions.ReluGraph
public import CORALean.NN.Layers.Definitions.Relu

@[expose] public section

/-!
# The exact network of a ReLU graph

What the theorems on a network with skip connections are about: the weights read as reals, exact
ReLUs. Its value at a point is `Real.GraphNet.eval`.

## Inputs
* `Γ` – the dimensions of the outputs before, the latest first
* `k` – the dimension of the last output
* `G` – the network in floats

## Output
* the network over the reals
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ReluGraph.network {Γ : List ℕ} {k : ℕ} (G : ReluGraph 𝕋 Γ k) :
    Real.GraphNet Γ k :=
  match G with
  | .done => .done
  | .layer L rest => .layer
      { src := L.src
        W := toRealMat L.W
        b := toRealVec L.b
        residuals := L.residuals.map fun r => ⟨r.src, toRealMat r.R⟩
        act := if L.relu then .elementwise fun _ => Real.relu else .identity } rest.network

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Theorems.ReluGraphLayersChainReal

@[expose] public section

/-!
# A row on the outputs of a network with skip connections

A row on the outputs of the list of layers has, at the real list's output, its value at the output
of the network that the graph stands for (`ReluGraph.layers_chainReal`). It carries the theorems on
lists of layers over to graphs.

## Inputs
* `G` – the network
* `a` – a row on the outputs of its layers
* `x` – a point of the input space

## Hypotheses
* none

## Conclusion
* the row's value at both outputs is the same
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluGraph.layers_row (G : ReluGraph 𝕋 [n] k) (a : Vec 𝕋 (ReluLayer.outDim n G.layers))
    (x : Vec ℝ n) : -- --- CONCL ---
    ∑ j, toReal (a j) * ReluLayer.chainReal n G.layers x j =
      ∑ j, toReal (a (Fin.cast (G.layers_chainReal x).fst.symm j)) *
        G.network.eval (GraphEnv.cons x fun p => p.elim0) j := by -- --- PROOF ---
  obtain ⟨h, hy⟩ := G.layers_chainReal x
  simp only [← hy]
  exact (Equiv.sum_comp (finCongr h.symm) fun j =>
    toReal (a j) * ReluLayer.chainReal n G.layers x j).symm

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

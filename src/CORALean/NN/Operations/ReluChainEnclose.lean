module

public import CORALean.NN.Operations.ReluChainGens
public import CORALean.NN.Operations.ReluChainThroughRelu
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# The zonotope of a ReLU chain at given slopes

What `Float.ReluLayer.encloseChain` computes on ℝ at slopes in `[0, 1]`, every error a generator
(`Float.ReluLayer.encloseChain_real`), from the slopes `α k i` of the ReLU layer `k` and its neuron
`i`: a linear layer maps the center and the generators, a ReLU takes them through its lines
(`ReluChain.throughRelu`).

## Inputs
* none

## Output
* the center and the generators of the output set, from the slopes and the input set's
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ReluChain.enclose : ∀ {n k : ℕ} (r : ReluChain ℝ n k), (ℕ → ℕ → ℝ) →
    ∀ {q : ℕ}, Vec ℝ n → (Fin q → Vec ℝ n) → Vec ℝ k × (Fin (r.gens q) → Vec ℝ k)
  | _, _, .nil, _, _, c, G => (c, G)
  | _, _, .linear W b rest, α, _, c, G => rest.enclose α (W *ᵥ c + b) fun j => W *ᵥ G j
  | _, _, .relu pass rest, α, _, c, G =>
    let Z := ReluChain.throughRelu pass (α 0) c G
    rest.enclose (fun k => α (k + 1)) Z.1 Z.2

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

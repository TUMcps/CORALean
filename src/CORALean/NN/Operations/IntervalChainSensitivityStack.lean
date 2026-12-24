module

public import CORALean.NN.Definitions.IntervalChain
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# The Jacobians of a chain at each activation

The chain rule back from the output with the chain's stored derivatives, which need not be
derivatives (ReLU: `[0 < t]`, as CORA.cpp's `ZonoNet::sensitivity`): the Jacobian of the outputs in
the inputs, and in each activation's inputs, the first activation first.

## Inputs
* none

## Output
* the Jacobian in the inputs, and those in the activations' inputs
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real

open Matrix


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def IntervalChain.sensitivityStack : ∀ {n k : ℕ}, IntervalChain n k → Vec ℝ n →
    Mat ℝ k n × List (Σ m, Mat ℝ k m)
  | _, _, .nil, _ => (1, [])
  | _, _, .linear W b rest, x =>
    let r := rest.sensitivityStack (W *ᵥ x + b)
    (r.1 * W, r.2)
  | n, _, .act σ σ' rest, x =>
    let r := rest.sensitivityStack fun i => σ (x i)
    let S := r.1 * Matrix.diagonal fun i => σ' (x i)
    (S, ⟨n, S⟩ :: r.2)

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

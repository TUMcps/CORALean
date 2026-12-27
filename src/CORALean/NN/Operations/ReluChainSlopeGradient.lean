module

public import CORALean.NN.Operations.ReluChainEnclose
public import CORALean.NN.Operations.ReluLineBackprop

@[expose] public section

/-!
# The gradient of the slopes of a ReLU chain's lines

CORA.cpp's `priv_alpha_gradients` over ℝ, at the slopes `α k i` of the ReLU layer `k` and its
neuron `i` and the input set `c`, `G`, for a function of the output zonotope with the derivatives
`gc` in its center and `gG j` in its generator `j`: from the last layer back, a linear
layer maps them by `Wᵀ`, a ReLU through its lines. A line of slope `a` has the offset and the error
`h / 2`, `h = max(-a l, u - a u)`, through which `ReluLine.backprop` takes a neuron's derivatives.

## Inputs
* none

## Output
* the derivatives in the input's center, in its generators, and in the slopes
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ReluChain.slopeGradient : ∀ {n k : ℕ}, ReluChain ℝ n k → (ℕ → ℕ → ℝ) →
    ∀ {q : ℕ}, Vec ℝ n → (Fin q → Vec ℝ n) → Vec ℝ k → (ℕ → Vec ℝ k) →
      Vec ℝ n × (Fin q → Vec ℝ n) × (ℕ → ℕ → ℝ)
  | _, _, .nil, _, _, _, _, gc, gG => (gc, fun j => gG j, fun _ _ => 0)
  | _, _, .linear W b rest, α, _, c, G, gc, gG =>
    let s := rest.slopeGradient α (W *ᵥ c + b) (fun j => W *ᵥ G j) gc gG
    (Wᵀ *ᵥ s.1, fun j => Wᵀ *ᵥ s.2.1 j, s.2.2)
  | n, _, .relu pass rest, α, q, c, G, gc, gG =>
    let Z := ReluChain.throughRelu pass (α 0) c G
    let s := rest.slopeGradient (fun k => α (k + 1)) Z.1 Z.2 gc gG
    -- the derivative in a neuron's error, that in the generator it added
    let reach i := ∑ t, if (ReluChain.errors pass).get t = i then s.2.1 (Fin.natAdd q t) i else 0
    let N i := ReluLine.backprop (pass i) (α 0 i) (c i) (fun j => G j i) (s.1 i)
      (fun j => s.2.1 (Fin.castAdd _ j) i) (reach i)
    (fun i => (N i).1, fun j i => (N i).2.1 j, fun
      | 0 => fun i => if h : i < n then (N ⟨i, h⟩).2.2 else 0
      | k + 1 => s.2.2 k)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

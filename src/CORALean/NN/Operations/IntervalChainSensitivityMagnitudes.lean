module

public import CORALean.NN.Operations.IntervalChainSensitivityStack
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Fold

@[expose] public section

/-!
# The sums and the largest entries of a chain's Jacobians

What CORA.cpp's `ZonoNet::sensitivity` orders the splits by: per input the largest `|Sᵢⱼ|` over the
outputs `i`, at least `φ`; per activation and input `j` of it the sum `∑ᵢ |Sᵢⱼ|` and the largest
`|Sᵢⱼ|`, at least `φ`. `S` are the Jacobians of `IntervalChain.sensitivityStack`.

## Inputs
* `n` – the inputs
* `k` – the outputs
* `r` – the chain
* `φ` – the floor
* `x` – the point

## Output
* the largest entries per input, and per activation the sums and the largest entries
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Real


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def IntervalChain.sensitivityMagnitudes {n k : ℕ} (r : IntervalChain n k) (φ : ℝ)
    (x : Vec ℝ n) : Vec ℝ n × List (Σ m, Vec ℝ m × Vec ℝ m) :=
  let J := r.sensitivityStack x
  -- `max(φ, maxᵢ |Sᵢⱼ|)`
  (fun j => Finset.univ.fold max φ fun i => |J.1 i j|,
    J.2.map fun ⟨m, S⟩ => ⟨m, fun j => ∑ i, |S i j|,
      fun j => Finset.univ.fold max φ fun i => |S i j|⟩)

end CORALean.Real


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

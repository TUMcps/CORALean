module

public import CORALean.NN.Definitions.ReluLineIsSmoothAlong
public import CORALean.NN.Operations.ReluChainThroughRelu
public import CORALean.NN.Definitions.ReluChain
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Where the lines of a ReLU chain have no kink

No line of the chain has a kink at `t` (`ReluLine.IsSmoothAlong`), for slopes and an input set that
move with `s`, layer by layer on the set that reaches it.

## Inputs
* none

## Output
* the proposition, of the slopes, the center and the generators along `s`, and `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix


-- =====================================  MAIN DEFINITION  ====================================== --

/-- No line of the chain has a kink at `t`, layer by layer on the set that reaches it. -/
def ReluChain.IsSmoothAlong : ∀ {n k : ℕ}, ReluChain ℝ n k → (ℝ → ℕ → ℕ → ℝ) →
    ∀ {q : ℕ}, (ℝ → Vec ℝ n) → (ℝ → Fin q → Vec ℝ n) → ℝ → Prop
  | _, _, .nil, _, _, _, _, _ => True
  | _, _, .linear W b rest, α, _, c, G, t =>
    rest.IsSmoothAlong α (fun s => W *ᵥ c s + b) (fun s j => W *ᵥ G s j) t
  | _, _, .relu pass rest, α, _, c, G, t =>
    (∀ i, ReluLine.IsSmoothAlong (pass i) (fun s => α s 0 i) (fun s => c s i)
      (fun s j => G s j i) t) ∧
      rest.IsSmoothAlong (fun s k => α s (k + 1))
        (fun s => (ReluChain.throughRelu pass (α s 0) (c s) (G s)).1)
        (fun s => (ReluChain.throughRelu pass (α s 0) (c s) (G s)).2) t

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

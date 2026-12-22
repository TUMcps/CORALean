module

public import CORALean.NN.Operations.ReluLayerHold
public import CORALean.NN.Operations.ReluLayerOutDim

@[expose] public section

/-!
# Held neurons keep the output width

The chain on remembered sides of its neurons (`ReluLayer.hold`) has the outputs of the chain.

## Inputs
* `n` – the inputs
* `L` – the layers
* `σ` – the sides

## Hypotheses
* none

## Conclusion
* both chains have the same output width
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.hold_outDim (n : ℕ) (L : List (ReluLayer 𝕋))
    (σ : List SetBasedNet.Side) : -- --- CONCL ---
    ReluLayer.outDim n (ReluLayer.hold L σ) = ReluLayer.outDim n L := by -- --- PROOF ---
  induction L generalizing n σ with
  | nil => rfl
  | cons L rest ih =>
    rw [ReluLayer.hold]
    split_ifs
    · rfl
    · simp only [ReluLayer.outDim, ReluLayer.step_holdLayer, ih]
    · simp only [ReluLayer.outDim, ih]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

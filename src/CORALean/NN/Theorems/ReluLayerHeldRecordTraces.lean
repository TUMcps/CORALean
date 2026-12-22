module

public import CORALean.NN.Operations.ReluLayerHeldRecord
public import CORALean.NN.Theorems.ReluLayerRecordTraces
public import CORALean.NN.Theorems.ReluLayerHoldChainReal

@[expose] public section

/-!
# `ReluLayer.heldRecord` traces the network on the sides remembered

At an input on the sides `σ`, the record of the forward pass of the chain with these neurons held
traces the network: every ReLU's input lies in its bounds, and the output is the network's.

## Inputs
* `n` – the inputs of the network
* `L` – the layers
* `σ` – the sides of neurons remembered
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `Z` – the input set
* `β` – weights of the input set
* `z` – a point of the input space

## Hypotheses
* `hβ` – the weights lie in `[-1, 1]`
* `hz` – the input set holds `z` at them
* `hσ` – `z` is on the sides

## Conclusion
* the held record traces the network from `z` to its output
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- A cast of the output's dimension keeps a trace. -/
private theorem ReluLayer.aux_castAt {n d d' : ℕ} {F : CrownNet 𝕋 n d} {x : Vec ℝ n} {y : Vec ℝ d}
    {y' : Vec ℝ d'} (h : F.Traces x y) (e : d = d') (h₁ : CrownNet 𝕋 n d = CrownNet 𝕋 n d')
    (h₂ : Vec ℝ d = Vec ℝ d') (hy : cast h₂ y = y') : (cast h₁ F).Traces x y' := by
  subst e
  subst hy
  exact h


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.heldRecord_traces (n : ℕ) (L : List (ReluLayer 𝕋)) (σ : List SetBasedNet.Side)
    (s : List (GraphSlots 𝕋)) (Z : Zonotope (Vec 𝕋 n)) {β : ℕ → ℝ} {z : Vec ℝ n}
    (hβ : ∀ j, |β j| ≤ 1) (hz : Z.ContainsAt (fun j => β j.1) z)
    (hσ : ∀ a ∈ σ, ReluLayer.HoldsSide n L a z) : -- --- CONCL ---
    (ReluLayer.heldRecord n L σ s Z).Traces z (ReluLayer.chainReal n L z) := by -- --- PROOF ---
  exact ReluLayer.aux_castAt (ReluLayer.record_traces n (ReluLayer.hold L σ) s Z hβ hz)
    (ReluLayer.hold_outDim n L σ) _ _ (ReluLayer.hold_chainReal n L σ hσ).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

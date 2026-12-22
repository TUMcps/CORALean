module

public import CORALean.NN.Operations.ReluLayerHeldChain
public import CORALean.NN.Theorems.ReluLayerEncloseChainEnclosesSharing
public import CORALean.NN.Theorems.ReluLayerHoldChainReal

@[expose] public section

/-!
# `ReluLayer.heldChain` encloses the network on the sides remembered

At every input on the sides `σ`, the enclosure of the chain with these neurons held contains the
network's output, at weights that extend the input's: the held chain has the network's output there
(`ReluLayer.hold_chainReal`).

## Inputs
* `n` – the inputs of the network
* `L` – the layers
* `σ` – the sides of neurons remembered
* `s` – the neurons whose errors get a generator, one entry per ReLU layer
* `α` – the slopes of crossing neurons, one entry per ReLU layer

## Hypotheses
* none

## Conclusion
* the held chain's zonotope encloses the network on the sides, sharing the input's weights
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- An enclosure of a function encloses another, up to a cast of the outputs, where they agree. -/
private theorem ReluLayer.aux_castAt {n d d' : ℕ} {D : Vec ℝ n → Prop}
    {E : Zonotope (Vec 𝕋 n) → Zonotope (Vec 𝕋 d)} {f : Vec ℝ n → Vec ℝ d} {g : Vec ℝ n → Vec ℝ d'}
    (hE : SetBasedNet.EnclosesSharing (fun _ => True) E f) (e : d = d')
    (h₁ : Zonotope (Vec 𝕋 d) = Zonotope (Vec 𝕋 d')) (h₂ : Vec ℝ d = Vec ℝ d')
    (hfg : ∀ z, D z → cast h₂ (f z) = g z) : -- --- CONCL ---
    SetBasedNet.EnclosesSharing D (fun Z => cast h₁ (E Z)) g := by -- --- PROOF ---
  subst e
  intro X β z hβ hz hD
  rw [← hfg z hD]
  exact hE X β z hβ hz trivial


-- =======================================  MAIN THEOREM  ======================================= --

theorem ReluLayer.heldChain_enclosesSharing (n : ℕ) (L : List (ReluLayer 𝕋))
    (σ : List SetBasedNet.Side) (s : List (GraphSlots 𝕋)) (α : List (Array 𝕋)) :
    SetBasedNet.EnclosesSharing (fun z => ∀ a ∈ σ, ReluLayer.HoldsSide n L a z)
      (ReluLayer.heldChain n L σ s α) (ReluLayer.chainReal n L) :=
  ReluLayer.aux_castAt (ReluLayer.encloseChain_enclosesSharing n (ReluLayer.hold L σ) s α)
    (ReluLayer.hold_outDim n L σ) _ _ fun _ hz => (ReluLayer.hold_chainReal n L σ hz).1

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

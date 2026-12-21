module

public import CORALean.NN.Definitions.IntervalChainFloatEncloses
public import CORALean.NN.Operations.IntervalChainOfReluLayersFloat
public import CORALean.NN.Operations.Basic
public import CORALean.NN.Theorems.ReluDerEnclosureEncloses
public import CORALean.NN.Theorems.ReluBoxEnclosureEncloses

@[expose] public section

/-!
# The chain of ReLU layers stands for the real ReLU network

`IntervalChain.ofReluLayers` stores `relu`'s box image and `reluDerEnclosure`, which enclose
`relu` and its derivative, so no `Encloses` hypothesis is left to a caller.

## Inputs
* `n` – number of inputs
* `L` – layers

## Hypotheses
* none

## Conclusion
* the chain encloses the real network it reads as
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem IntervalChain.ofReluLayers_encloses (n : ℕ)
    (L : List (ReluLayer 𝕋)) : -- --- CONCL ---
    (IntervalChain.ofReluLayers n L).2.Encloses
      (IntervalChain.ofReluLayers n L).2.reluReal := by -- --- PROOF ---
  induction L generalizing n with
  | nil => exact .nil
  | cons L rest ih =>
    obtain ⟨m, c, W, b, relu⟩ := L
    by_cases h : c = n
    · subst h
      rw [IntervalChain.ofReluLayers, dif_pos rfl]
      dsimp only
      refine .linear ?_
      -- the activation's two enclosures, where the layer has one
      cases relu
      · exact ih m
      · exact .act reluBoxEnclosure_encloses reluDerEnclosure_encloses (ih m)
    · rw [IntervalChain.ofReluLayers, dif_neg h]
      exact IntervalChain.Encloses.nil

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

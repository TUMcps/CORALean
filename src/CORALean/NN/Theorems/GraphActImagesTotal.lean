module

public import CORALean.NN.Definitions.GraphNetFloat

@[expose] public section

/-!
# Relaxations sound on every box give an image of the activation

## Inputs
* `m` – the neurons
* `R` – one relaxation per neuron
* `σ` – one function per neuron
* `slots` – the neurons with a generator

## Hypotheses
* `h` – every relaxation encloses its function

## Conclusion
* the activation of these relaxations, without an image of its outputs, is an image of `σ`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem GraphAct.images_total {m : ℕ} {R : Fin m → Relaxation 𝕋} {σ : Fin m → ℝ → ℝ}
    (slots : GraphSlots 𝕋) (h : ∀ i, (R i).Encloses (σ i)) :
    GraphAct.Images (GraphAct.elementwise (m := m) R slots)
      (Real.GraphAct.elementwise σ) := by
  -- no domain to leave, no image to hold
  exact .elementwise slots (by simp) (fun _ _ i _ hl hu => (h i).sound hl hu) (by simp)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

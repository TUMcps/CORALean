module

public import CORALean.NN.Operations.CrownNetWindowBounds
public import CORALean.NN.Theorems.CrownNetAlphaBoundLe
public import CORALean.NN.Theorems.CrownNetWindowTraces

@[expose] public section

/-!
# The bounds of a window hold of the neurons

The window computes the values of the whole chain at its slots (`CrownNet.window_traces`), so the
bounds of a slot hold of the neuron that it names.

## Inputs
* `n` – the inputs of the chain
* `k` – its outputs
* `F` – the chain up to the neurons
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `I` – slots of the inputs
* `O` – slots of the outputs of every linear layer
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`

## Conclusion
* where the window holds every input that it reads, the value of the neuron that a slot names lies
  between the slot's bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.windowBounds_holds {n k : ℕ} (F : CrownNet 𝕋 n k) (x₀ r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) (I : Array (Option ℕ))
    (O : List (Array (Option ℕ))) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) : -- --- CONCL ---
    ∀ L ∈ F.windowBounds x₀ r o steps step I O, ∀ (j : Fin k) (l u : 𝕋),
      (some j.val, l, u) ∈ L → toReal l ≤ y j ∧ y j ≤ toReal u := by -- --- PROOF ---
  intro L hL j l u hj
  obtain ⟨⟨K, G⟩, hG, rfl⟩ := Option.map_eq_some_iff.mp hL
  obtain ⟨s, -, hs⟩ := List.mem_map.mp hj
  simp only [Prod.mk.injEq] at hs
  obtain ⟨hs, rfl, rfl⟩ := hs
  have ht := F.window_traces I O h _ hG
  -- the window's input lies in the window's box
  have hb : ∀ t, |gatherSlots 0 I x t - toReal (gatherSlots zero I x₀ t)| ≤
      toReal (gatherSlots zero I r t) := by
    intro t
    simp only [gatherSlots]
    split
    · split_ifs
      · exact hx _
      · simp [toReal_zero]
    · simp [toReal_zero]
  have h1 := G.alphaBound_le (step_slotRow one s) _ _ o steps step hb ht
  have h2 := G.alphaBound_le (step_slotRow (neg one) s) _ _ o steps step hb ht
  -- the slot's row reads the neuron
  have hv : gatherSlots 0 K y s = y j := by simp only [gatherSlots, hs, dif_pos j.isLt]
  have unit : ∀ a : 𝕋, ∑ t, toReal (step_slotRow a s t) * gatherSlots 0 K y t = toReal a * y j := by
    intro a
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [step_slotRow, hts, toReal_zero])
      (fun h => absurd (Finset.mem_univ _) h), hv]
    simp [step_slotRow]
  rw [unit, toReal_one, one_mul] at h1
  rw [unit, toReal_neg, toReal_one, neg_one_mul] at h2
  exact ⟨h1, by rw [toReal_neg]; linarith⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

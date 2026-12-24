module

public import CORALean.NN.Theorems.CrownNetAlphaBoundLe

@[expose] public section

/-!
# The bound of a neuron taken over by another

The lower bound of neuron `j` is one of neuron `i` once CROWN's bound of the row `e_i - e_j` is
added. For two neurons whose computed forms are equal this bound is what the pass books for its own
rounding (`CrownRow`'s slack and gap), which no fixed number of ulps replaces; for neurons that are
the same (`CrownNet.sameForm`) nothing has to be added.

## Inputs
* `n` – number of inputs
* `k` – number of neurons
* `F` – the chain up to the neurons
* `i` – the neuron that takes the bound over
* `j` – the neuron with the bound `m`
* `m` – a lower bound of neuron `j`
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the number of steps
* `step` – Adam's step
* `x` – a point of the box
* `y` – its output

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain traces `x` to `y`
* `hij` – the neurons differ
* `hm` – `m` is a lower bound of neuron `j`

## Conclusion
* the widened bound is a lower bound of neuron `i`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.copiedBound_holds {n k : ℕ} (F : CrownNet 𝕋 n k) (i j : Fin k) (m : 𝕋)
    (x₀ r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) {x : Vec ℝ n}
    {y : Vec ℝ k} (hx : ∀ t, |x t - toReal (x₀ t)| ≤ toReal (r t)) (h : F.Traces x y) (hij : i ≠ j)
    (hm : toReal m ≤ y j) : -- --- CONCL ---
    toReal (addDown m (F.alphaBound (fun t => if t = i then one else if t = j then neg one
      else zero) x₀ r o steps step)) ≤ y i := by -- --- PROOF ---
  have h1 := F.alphaBound_le (fun t => if t = i then one else if t = j then neg one else zero)
    x₀ r o steps step hx h
  -- the row at the output is the difference of the two values
  have h2 : ∑ t, toReal (if t = i then one else if t = j then neg one else (zero : 𝕋)) * y t =
      y i - y j := by
    have : ∀ t, toReal (if t = i then one else if t = j then neg one else (zero : 𝕋)) * y t =
        (if t = i then y t else 0) - if t = j then y t else 0 := fun t => by
      by_cases ha : t = i
      · have hb : t ≠ j := fun hb => hij (ha.symm.trans hb)
        simp [ha, hij, toReal_one]
      · by_cases hb : t = j <;> simp [ha, hb, toReal_neg, toReal_one, toReal_zero, Ne.symm hij]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h2] at h1
  exact (addDown_le_add _ _).trans (by linarith)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

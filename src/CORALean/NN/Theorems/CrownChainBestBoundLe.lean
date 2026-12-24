module

public import CORALean.NN.Operations.CrownChainBestBound
public import CORALean.NN.Theorems.CrownChainBackwardBoundLe

@[expose] public section

/-!
# The best backward bound of a chain holds

`CrownChain.backwardBound_le` at the slopes of every step.

## Inputs
* `F` – the chain
* `products` – the share of McCormick's planes to start with
* `Λ` – the row on the outputs
* `x₀` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `x` – a point of the box
* `y` – its outputs

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain maps `x` to `y`, every layer within its bounds

## Conclusion
* the best bound is at most the row at `y`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownChain.bestBound_le (F : CrownChain 𝕋 n k) (products : Option 𝕋)
    (Λ : Vec 𝕋 k) (x₀ r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋)
    {x : Vec ℝ n} {y : Vec ℝ k} (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j))
    (h : F.Traces x y) : -- --- CONCL ---
    toReal (F.bestBound products Λ x₀ r o steps step) ≤ ∑ i, toReal (Λ i) * y
      i := by -- --- PROOF ---
  have key := fun α => F.backwardBound_le α Λ x₀ r hx h
  unfold CrownChain.bestBound
  split_ifs
  · exact key _
  -- every step takes the larger of the best so far and a bound
  refine List.foldlRecOn (motive := fun b : 𝕋 => toReal b ≤ _) _ _ (key _) fun b hb α _ => ?_
  rw [toReal_maximum]
  exact max_le hb (key _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

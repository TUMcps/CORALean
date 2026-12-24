module

public import CORALean.NN.Operations.CrownNetBestBound

@[expose] public section

/-!
# The best of CROWN's bounds over an ascent is a bound

Where the backward bound of the chain at every slopes lies below a value, so does the best one of
the ascent.

## Inputs
* `make` – the chain at slopes
* `start` – the slopes before the first step
* `Λ` – the row on the outputs
* `x` – the box's center
* `r` – the box's radius
* `o` – Adam's numbers
* `steps` – the steps of the ascent
* `step` – Adam's step
* `s` – a value that no backward bound exceeds

## Hypotheses
* `h` – the bound at every slopes is at most `s`

## Conclusion
* the best bound is at most `s`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.bestBound_le (make : List (Array 𝕋) → CrownNet 𝕋 n k) (start : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (x r : Vec 𝕋 n) (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) {s : ℝ}
    (h : ∀ α, toReal ((make α).backwardBound Λ x r) ≤ s) : -- --- CONCL ---
    toReal (CrownNet.bestBound make start Λ x r o steps step) ≤ s := by -- --- PROOF ---
  unfold CrownNet.bestBound
  -- every step takes the larger of the best so far and a bound
  refine List.foldlRecOn (motive := fun b : 𝕋 × List (Array 𝕋 × Array 𝕋 × Array 𝕋) =>
    toReal b.1 ≤ s) _ _ (h []) fun b hb t _ => ?_
  show toReal (maximum b.1 _) ≤ s
  rw [toReal_maximum]
  exact max_le hb (h _)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Operations.CrownNetAlphaBound
public import CORALean.NN.Theorems.CrownNetWithNodeBackwardBoundLe

@[expose] public section

/-!
# CROWN's bound at its best slopes holds

Each step's bound is `CrownNet.withNode_backwardBound_le` without splits, and so is their maximum.

## Inputs
* `F` – the chain
* `Λ` – the row on the outputs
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

## Conclusion
* the bound of the row is at most the row at `y`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- ----------------------------------------  AUXILIARY  ----------------------------------------- --

/-- Every input lies in the node without splits. -/
private theorem CrownNet.aux_noSplit {n k : ℕ} (F : CrownNet 𝕋 n k) (x : Vec ℝ n) : -- --- CONCL ---
    F.Meets [] x := by -- --- PROOF ---
  induction F with
  | nil => trivial
  | linear W b rest ih => exact ih _
  | split m rest ih => exact ih _
  | act l u sl bl su bu rest ih => exact ⟨fun i => ⟨by simp, by simp⟩, ih _⟩


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.alphaBound_le (F : CrownNet 𝕋 n k) (Λ : Vec 𝕋 k) (x₀ r : Vec 𝕋 n)
    (o : SetBasedNet.AdamOptions 𝕋) (steps : ℕ) (step : 𝕋) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) : -- --- CONCL ---
    toReal (F.alphaBound Λ x₀ r o steps step) ≤ ∑ i, toReal (Λ i) * y i := by -- --- PROOF ---
  have key : ∀ α, toReal ((F.withNode [] α []).backwardBound Λ x₀ r) ≤ ∑ i, toReal (Λ i) * y i :=
    fun α => CrownNet.withNode_backwardBound_le F [] α [] Λ x₀ r hx h (CrownNet.aux_noSplit F x)
  -- the maximum over the steps
  have hfold : ∀ (l : List (List (Array 𝕋))) (m : 𝕋), toReal m ≤ ∑ i, toReal (Λ i) * y i →
      toReal (l.foldl (fun best α => maximum best ((F.withNode [] α []).backwardBound Λ x₀ r)) m) ≤
        ∑ i, toReal (Λ i) * y i := by
    intro l
    induction l with
    | nil => exact fun m hm => hm
    | cons α l ih =>
      intro m hm
      exact ih _ (by rw [toReal_maximum]; exact max_le hm (key α))
  exact hfold _ _ (key [])

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

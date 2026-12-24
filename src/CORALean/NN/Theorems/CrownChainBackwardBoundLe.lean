module

public import CORALean.NN.Operations.CrownChainBackwardBound
public import CORALean.NN.Theorems.CrownChainBackwardRowLeast
public import CORALean.NN.Theorems.CrownRowBoxBoundLe

@[expose] public section

/-!
# The backward bound of a chain holds at any slopes

`CrownChain.backwardRow_least` from a row without a gap, and `CrownRow.boxBound_le`.

## Inputs
* `F` – the chain
* `α` – the slopes, any
* `Λ` – the row on the outputs
* `x₀` – the box's center
* `r` – the box's radius
* `x` – a point of the box
* `y` – its outputs

## Hypotheses
* `hx` – the point lies in the box
* `h` – the chain maps `x` to `y`, every layer within its bounds

## Conclusion
* the bound is at most the row at `y`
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

theorem CrownChain.backwardBound_le (F : CrownChain 𝕋 n k) (α : List (Array 𝕋))
    (Λ : Vec 𝕋 k) (x₀ r : Vec 𝕋 n) {x : Vec ℝ n} {y : Vec ℝ k}
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (h : F.Traces x y) :
    toReal (F.backwardBound α Λ x₀ r) ≤ ∑ i, toReal (Λ i) * y i := by
  obtain ⟨g, b⟩ := F.backwardRow_least α ⟨Λ, fun _ => zero, zero, zero⟩ (by simp [toReal_zero]) h
  refine ((CrownRow.boxBound_le _ x₀ r g hx).trans b).trans (le_of_eq ?_)
  simp [CrownRow.least, toReal_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

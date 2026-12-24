module

public import CORALean.NN.Operations.CrownBackwardBoundFloat
public import CORALean.NN.Theorems.CrownNetBackwardLeFloat
public import CORALean.NN.Theorems.CrownRowBoxBoundLe

@[expose] public section

/-!
# CROWN's backward bound in floats is sound

CORA.cpp's request `backward_bound_sound`, at every `SoundFloatArithmetic`: for a float network
whose exact counterpart has its activations' inputs in their boxes `[l_k, u_k]` and its lines
holding there, the float backward bound is at most `Λ · N(x)` at every `x` of the box
`|x - x₀| ≤ r`. `CrownNet.backward_le` at `x` and `CrownRow.boxBound_le`.

## Inputs
* `F` – the float network
* `R` – the exact network
* `Λ` – the row on the outputs
* `x₀` – the box's center
* `r` – the box's radius
* `x` – a point of the box

## Hypotheses
* `hF` – `R` has `F`'s data, read as reals
* `hx` – the point lies in the box
* `hv` – every activation's input lies in its box at `x`, and the lines hold there

## Conclusion
* the float backward bound is at most the row on the outputs at `N(x)`
-/

-- Authors:       Claude Opus 5.5
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.backwardBound_le {F : CrownNet 𝕋 n k} {R : Real.CrownNet n k}
    (hF : F.Images R) (Λ : Vec 𝕋 k) (x₀ r : Vec 𝕋 n) (x : Vec ℝ n)
    (hx : ∀ j, |x j - toReal (x₀ j)| ≤ toReal (r j)) (hv : R.Holds x) :
    toReal (F.backwardBound Λ x₀ r) ≤ ∑ i, toReal (Λ i) * R.eval x i := by
  obtain ⟨hg, hback⟩ := CrownNet.backward_le hF Λ x hv
  set ρ := F.backward Λ with hρ
  refine (CrownRow.boxBound_le _ x₀ r hg hx).trans ?_
  exact hback

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Operations.CrownBackwardFloat
public import CORALean.NN.Theorems.CrownNetBackwardRowLeast

@[expose] public section

/-!
# CROWN's backward pass in floats is a lower bound

The float pass's row `μ`, constant `c`, slack `s` and gap `g` bound the exact network from below
at every input `x` where it is `Holds`: `μ · x + c - s - g · |x| ≤ Λ · N(x)`, with `g ≥ 0`:
`CrownNet.backwardRow_least` from the row `Λ`, which has no gap.

## Inputs
* `F` – the float network
* `R` – the exact network
* `Λ` – the row on the outputs
* `x` – the network's input, where the bound is read

## Hypotheses
* `hF` – `R` has `F`'s data, read as reals
* `hv` – every activation's input lies in its box, and the lines hold there

## Conclusion
* the gap is not negative, and the row at `x` plus the constant, less the slack and the gap at
  `|x|`, is at most the row on the outputs at `N(x)`
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       23-November-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n k : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem CrownNet.backward_le {F : CrownNet 𝕋 n k} {R : Real.CrownNet n k} (hF : F.Images R)
    (Λ : Vec 𝕋 k) (x : Vec ℝ n) (hv : R.Holds x) : -- --- CONCL ---
    (∀ j, 0 ≤ toReal ((F.backward Λ).gap j)) ∧
      ∑ j, toReal ((F.backward Λ).row j) * x j + toReal (F.backward Λ).const
        - toReal (F.backward Λ).slack - ∑ j, toReal ((F.backward Λ).gap j) * |x j|
        ≤ ∑ i, toReal (Λ i) * R.eval x i := by -- --- PROOF ---
  have h := CrownNet.backwardRow_least hF ⟨Λ, fun _ => zero, zero, zero⟩ (by simp [toReal_zero]) x
      hv
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  simp [CrownRow.least, toReal_zero]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

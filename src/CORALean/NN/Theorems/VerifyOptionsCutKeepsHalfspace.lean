module

public import CORALean.NN.Operations.VerifyOptionsCut
public import CORALean.ContSet.Interval.Float.Theorems.ContractHalfspaceOuter
public import CORALean.ContSet.Interval.Float.Theorems.ContractHalfspaceRowSumOuter

@[expose] public section

/-!
# Both orders of Fourier-Motzkin's sums are sound

CORA.cpp's `fourier_motzkin_order` picks the cut of a box by a row: `"coralean"`
(`Interval.contractHalfspace_outer`) or `"cora"` (`Interval.contractHalfspaceRowSum_outer`).

## Inputs
* `o` – the options
* `q` – the number of factors

## Hypotheses
* none

## Conclusion
* the options' cut keeps every point of its box in its halfspace
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem SetBasedNet.VerifyOptions.cut_keepsHalfspace (o : SetBasedNet.VerifyOptions 𝕋) {q : ℕ} :
    (o.cut (q := q)).KeepsHalfspace := by
  unfold SetBasedNet.VerifyOptions.cut
  split
  · exact fun B a b _ hx => Interval.contractHalfspaceRowSum_outer B a b hx
  · exact fun B a b _ hx => Interval.contractHalfspace_outer B a b hx

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

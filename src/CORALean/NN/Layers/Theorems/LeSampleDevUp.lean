module

public import CORALean.NN.Layers.Operations.SampleDevUp
public import CORALean.NN.Layers.Theorems.EvalPolyDownLe
public import CORALean.NN.Layers.Definitions.Enclosure
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `sampleDevUp` bounds the deviation from above

## Inputs
* `E` – enclosure of the activation
* `c` – fit coefficients
* `x` – the sample

## Hypotheses
* `hE` – the enclosure brackets the activation

## Conclusion
* the activation minus the fit at `x` is at most `sampleDevUp`
-/

-- Authors:       Claude Opus 5.5
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {σ : ℝ → ℝ} {m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem le_sampleDevUp {E : Enclosure 𝕋} (hE : E.Encloses σ) (c : Fin (m + 1) → 𝕋)
    (x : 𝕋) : -- --- CONCL ---
    σ (toReal x) - Real.evalPoly (fun k => toReal (c k)) (toReal x)
      ≤ toReal (sampleDevUp E c x) := by -- --- PROOF ---
  have h1 := sub_le_subUp (E.enclose x).sup (evalPolyDown c x)
  have h2 := hE.le_hi x
  have h3 := evalPolyDown_le c x
  rw [sampleDevUp]
  linarith

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

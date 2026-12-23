module

public import CORALean.NN.Layers.Operations.RegressionSlope
public import CORALean.NN.Layers.Operations.SigmoidExtremumRelaxation

@[expose] public section

/-!
# The sigmoid relaxation at the regression line, with the exact error

CORA's `nnSigmoidLayer` at its default `poly_method = 'regression'`, order 1: the regression line of
`regressionSlope` with the error of the extremum of `σ t - m t` (`sigmoidExtremumRelaxation`). The
slope is whatever the floats gave.

## Inputs
* `k` – reduction depth of the exponential, also the steps of the root and the logarithm

## Output
* relaxation of the sigmoid with the regression slope and the error of its extremum
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The relaxation of the extremum's error at the regression slope. -/
def sigmoidRegressionExactRelaxation (k : ℕ) : Relaxation 𝕋 :=
  sigmoidExtremumRelaxation k (regressionSlope (sigmoidEnclosure k))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

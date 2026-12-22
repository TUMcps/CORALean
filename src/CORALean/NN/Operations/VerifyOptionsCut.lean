module

public import CORALean.NN.Definitions.VerifyOptionsFloat
public import CORALean.ContSet.ConZonotope.Float.Definitions.HalfspaceCut
public import CORALean.ContSet.Interval.Float.Operations.ContractHalfspace
public import CORALean.ContSet.Interval.Float.Operations.ContractHalfspaceRowSum

@[expose] public section

/-!
# The cut of a factor box by a row in the order of the options

CORA.cpp's `fourier_motzkin_order`: `"cora"` takes a row's sum less its term, `"coralean"` the sum
of the other terms.

## Inputs
* `𝕋` – the dtype
* `o` – the options
* `q` – the number of factors

## Output
* the contraction of a box by one row
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float


-- =====================================  MAIN DEFINITION  ====================================== --

def SetBasedNet.VerifyOptions.cut {𝕋 : Type} [FloatOps 𝕋] (o : SetBasedNet.VerifyOptions 𝕋)
    {q : ℕ} : ConZonotope.HalfspaceCut 𝕋 q :=
  if o.rowSum then Interval.contractHalfspaceRowSum else Interval.contractHalfspace

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

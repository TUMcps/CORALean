module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# The derivatives of tanh's line from the sigmoid's

`tanh x = 2 σ(2 x) - 1`, so tanh's line on `[l, u]` is the sigmoid's on `[2 l, 2 u]`, the slope
times 4, the offset times 2 and less 1, the error times 2; each has a further factor 2 through the
bounds. CORA.cpp's `aux_tanh_jacobian`.

## Inputs
* `J` – the derivatives of the sigmoid's line on the doubled range

## Output
* the derivatives of tanh's line
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def LineJacobian.doubled (J : LineJacobian ℝ) : LineJacobian ℝ :=
  { slopeL := 8 * J.slopeL, slopeU := 8 * J.slopeU, offsetL := 4 * J.offsetL
    offsetU := 4 * J.offsetU, errorL := 4 * J.errorL, errorU := 4 * J.errorU }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# The derivatives of the square's line

The line of `x²` on `[l, u]` between the chord and the parallel tangent, `m = (l + u) / 2`: the
slope `l + u`, the offset `-(l u + m²) / 2` and the error `(u - l)² / 8`
(`squareChordTangentRelaxation`). CORA.cpp's `aux_square_jacobian`.

## Inputs
* `l` – the lower bound
* `u` – the upper bound

## Output
* the derivatives of the line in the bounds
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def squareLineJacobian (l u : ℝ) : LineJacobian ℝ :=
  let m := (l + u) / 2
  { slopeL := 1, slopeU := 1
    offsetL := -((u + m) / 2), offsetU := -((l + m) / 2)
    errorL := -((u - l) / 4), errorU := (u - l) / 4 }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

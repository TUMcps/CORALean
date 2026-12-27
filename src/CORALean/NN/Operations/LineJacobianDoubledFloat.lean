module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The derivatives of tanh's line from the sigmoid's, on floats

`LineJacobian.doubled` on brackets: the factors 8 and 4 are repeated doublings, each rounded
outward. At round-to-nearest CORA.cpp's `aux_tanh_jacobian`.

## Inputs
* `J` – the brackets for the sigmoid's line on the doubled range

## Output
* the brackets of the derivatives
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def LineJacobian.doubledFloat (J : LineJacobian (Bracket 𝕋)) : LineJacobian (Bracket 𝕋) :=
  let two := fun I : Bracket 𝕋 => I + I
  { slopeL := two (two (two J.slopeL)), slopeU := two (two (two J.slopeU))
    offsetL := two (two J.offsetL), offsetU := two (two J.offsetU)
    errorL := two (two J.errorL), errorU := two (two J.errorU) }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

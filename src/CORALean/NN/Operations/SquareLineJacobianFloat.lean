module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The derivatives of the square's line, on floats

`squareLineJacobian` on brackets, every operation rounded outward. At round-to-nearest every bracket
is a point, CORA.cpp's `aux_square_jacobian`.

## Inputs
* `l` – the lower bound
* `u` – the upper bound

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

def squareLineJacobianFloat (l u : 𝕋) : LineJacobian (Bracket 𝕋) :=
  let L := Bracket.point l
  let U := Bracket.point u
  let m := (L + U).half
  let quarter := (U - L).half.half
  { slopeL := .point one, slopeU := .point one
    offsetL := -(U + m).half, offsetU := -(L + m).half
    errorL := -quarter, errorU := quarter }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

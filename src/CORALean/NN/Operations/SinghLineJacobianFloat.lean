module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Operations.Basic

@[expose] public section

/-!
# The derivatives of Singh's line of the sigmoid, on floats

`singhLineJacobian` on brackets, every operation rounded outward; a comparison that the brackets
leave open takes the hull of both cases. At round-to-nearest every bracket is a point, CORA.cpp's
`aux_sigmoid_singh_jacobian`.

## Inputs
* `k` – the exponential's precision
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

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def singhLineJacobianFloat (k : ℕ) (l u : 𝕋) : LineJacobian (Bracket 𝕋) :=
  let L := Bracket.point l
  let U := Bracket.point u
  let zero := Bracket.point (FloatOps.zero : 𝕋)
  let one := Bracket.point (FloatOps.one : 𝕋)
  let sl := L.sigmoid k
  let su := U.sigmoid k
  -- 1. the first and second derivatives at the ends, and the slope
  let dl := sl * (one - sl)
  let du := su * (one - su)
  let ddl := dl * (one - (sl + sl))
  let ddu := du * (one - (su + su))
  let m := dl.min du
  -- 2. the slope moves with the end of the smaller derivative
  let left := dl.isLe du
  let ml := Bracket.pick left ddl zero
  let mu := Bracket.pick left zero ddu
  -- 3. the values at the ends, and the sign of their distance
  let loL := dl - m - L * ml
  let loU := -(L * mu)
  let hiL := -(U * ml)
  let hiU := du - m - U * mu
  let s := Bracket.pick ((sl - m * L).isLe (su - m * U)) one (-one)
  -- 4. the middle and half of the distance
  { slopeL := ml, slopeU := mu, offsetL := (hiL + loL).half, offsetU := (hiU + loU).half
    errorL := (s * (hiL - loL)).half, errorU := (s * (hiU - loU)).half }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

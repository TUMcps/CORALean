module

public import CORALean.NN.Layers.Definitions.LineJacobian
public import CORALean.NN.Layers.Definitions.Sigmoid

@[expose] public section

/-!
# The derivatives of Singh's line of the sigmoid

The line of DeepZ's transformer (`Real.deepZSShape`) has the smaller of the derivatives at the ends
as its slope `m`; its offset and its error are the middle and half of the distance of
`lo = σ(l) - m l` and `hi = σ(u) - m u`. Only the end with the smaller derivative moves the slope.
CORA.cpp's `aux_sigmoid_singh_jacobian`.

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

open Real (sigmoid)


-- =====================================  MAIN DEFINITION  ====================================== --

open Classical in
noncomputable def singhLineJacobian (l u : ℝ) : LineJacobian ℝ :=
  let σ := Real.sigmoid
  -- 1. the first and second derivatives at the ends, and the slope
  let dl := σ l * (1 - σ l)
  let du := σ u * (1 - σ u)
  let ddl := dl * (1 - σ l * 2)
  let ddu := du * (1 - σ u * 2)
  let m := min dl du
  -- 2. the slope moves with the end of the smaller derivative
  let ml := if dl ≤ du then ddl else 0
  let mu := if dl ≤ du then 0 else ddu
  -- 3. the values at the ends, and the sign of their distance
  let loL := dl - m - l * ml
  let loU := -(l * mu)
  let hiL := -(u * ml)
  let hiU := du - m - u * mu
  let s : ℝ := if σ l - m * l ≤ σ u - m * u then 1 else -1
  -- 4. the middle and half of the distance
  { slopeL := ml, slopeU := mu, offsetL := (hiL + loL) / 2, offsetU := (hiU + loU) / 2
    errorL := s * (hiL - loL) / 2, errorU := s * (hiU - loU) / 2 }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

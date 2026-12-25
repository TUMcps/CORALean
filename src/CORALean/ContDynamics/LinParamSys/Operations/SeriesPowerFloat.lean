module

public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Zonotope.Float.Instances

@[expose] public section

/-!
# The box of the `i`-th power of a series

A series of the mappings of a parametric system keeps its first powers as matrix zonotopes and the
later ones as interval matrices; this is the box of either.

## Inputs
* `zonoPowers` – powers `1, …, z` as matrix zonotopes
* `intPowers` – powers `z+1, …` as interval matrices
* `i` – order, from `1`

## Output
* interval matrix of the power, zero past the series
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       25-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of the `i`-th power, CORA.cpp's `priv_power`. -/
def LinParamSys.seriesPower (zonoPowers : List (Zonotope (Mat 𝕋 n n)))
    (intPowers : List (Interval (Mat 𝕋 n n))) (i : ℕ) : Interval (Mat 𝕋 n n) :=
  if i ≤ zonoPowers.length then
    (zonoPowers.getD (i - 1) (Zonotope.pointMat fun _ _ => zero)).matInterval
  else intPowers.getD (i - zonoPowers.length - 1) (Interval.point fun _ _ => zero)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

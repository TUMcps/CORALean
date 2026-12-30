module

public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.Global.Float.EuclideanNorm

@[expose] public section

/-!
# `Zonotope.hausdorffDistBoxNaiveSq`

CORA's `@zonotope/dH2box` with the method `'naive'`, squared: the squared Euclidean length of the
half widths `(sup - inf)/2` of the interval enclosure, every operation rounded up. CORA.cpp takes
the square root.

## Inputs
* `Z` – zonotope

## Output
* the square of the bound on the Hausdorff distance between `Z` and its box
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       30-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Zonotope.hausdorffDistBoxNaiveSq (Z : Zonotope (Vec 𝕋 n)) : 𝕋 :=
  let B := Z.interval
  sqSumUp fun i => half (subUp (B.sup i) (B.inf i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

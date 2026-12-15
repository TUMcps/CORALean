module

public import CORALean.ContSet.Conversion.Float.Operations.Interval_to_ZonotopeHalfWidth
public import CORALean.ContSet.Conversion.Float.Operations.PolyZonotope_to_ZonotopeFold
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_Interval
public import CORALean.ContSet.Conversion.Float.Operations.Zonotope_to_PolyZonotope
public import CORALean.ContSet.PolyZonotope.Float.Operations.Construct
public import CORALean.ContSet.Zonotope.Float.Operations.Split

@[expose] public section

/-!
# `PolyZonotope.splitBox`, over a floating-point scalar

CORA.cpp's `split(pZ, dim)`: the set is enclosed by the box of its zonotope enclosure
(`zonotopeFold`, then `Zonotope.interval`), the box is the zonotope of its midpoint and
half-widths (`Interval.zonotopeHalfWidth`, a generator for every coordinate), and that zonotope is
halved along the generator of coordinate `dim` (`Zonotope.split`). Each half is a polynomial
zonotope with the identity exponents (`Zonotope.polyZonotope`), through CORA's constructor
(`construct`, which drops the generator of a flat coordinate). The halves cover the set
(`splitBox_outer`); they are boxes, so the dependencies are lost. CORA splits the parallelotope
`reduce(zonotope(pZ), 'methC', 1)` instead, which `PolyZonotope.split` follows.

## Inputs
* `order` – column order of CORA's constructor
* `pZ` – polynomial zonotope
* `dim` – coordinate to cut

## Output
* the halves below and above the center along `dim`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `split(pZ, dim)` as CORA.cpp computes it: the halves of the box along coordinate `dim`. -/
def PolyZonotope.splitBox (order : ℕ → Array (Array ℕ) → Array ℕ) (pZ : PolyZonotope (Vec 𝕋 n))
    (dim : Fin n) : PolyZonotope (Vec 𝕋 n) × PolyZonotope (Vec 𝕋 n) :=
  -- 1. the box of the zonotope enclosure, a generator for every coordinate
  let B := pZ.zonotopeFold.interval.zonotopeHalfWidth
  -- 2. its halves along the generator of coordinate `dim`
  let H := B.split dim
  -- 3. as polynomial zonotopes, through CORA's constructor
  (H.1.polyZonotope.construct order, H.2.polyZonotope.construct order)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

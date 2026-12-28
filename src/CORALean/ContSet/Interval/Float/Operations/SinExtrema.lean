module

public import CORALean.ContSet.Interval.Float.Operations.CosExtrema

@[expose] public section

/-!
# The sine of a box as CORA.cpp computes it

`sin.cpp`: the cosine (`Interval.cosExtrema`) of the box shifted down by `π / 2`.

## Inputs
* `cos` – cosine
* `ceil` – least integer above
* `pi` – π
* `I` – box

## Output
* box of the sines of the points of `I`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The box of the sines of a box. -/
def Interval.sinExtrema (cos ceil : 𝕋 → 𝕋) (pi : 𝕋) (I : Interval (Vec 𝕋 n)) :
    Interval (Vec 𝕋 n) :=
  let halfPi := divUp pi (addUp one one)
  Interval.cosExtrema cos ceil pi
    ⟨fun i => addUp (I.inf i) (neg halfPi), fun i => addUp (I.sup i) (neg halfPi)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

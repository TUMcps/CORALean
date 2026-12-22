module

public import CORALean.Global.Float.HalfRounded
public import CORALean.ContSet.PolyZonotope.Float.Operations.LinCombGI

@[expose] public section

/-!
# What `linComb`'s stored independent generators fall short by

Split out of `LinComb.lean` (issue #62): read again by
`Theorems/LinCombOuter.lean`, outside this file.

## Inputs
* `pZ₁` – first polynomial zonotope
* `pZ₂` – second polynomial zonotope

## Output
* gap between rounded-up and rounded-down independent generators
-/

-- Authors:       Claude Opus 5
-- Written:       06-September-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- What the stored independent generators fall short by: the gap between the
two directed roundings, which a coefficient in `[-1,1]` then spreads either
way. -/
def PolyZonotope.linCombGIDiff (pZ₁ pZ₂ : PolyZonotope (Vec 𝕋 n)) : Mat 𝕋 n (pZ₁.q + pZ₂.q) :=
  fun i j => subUp (PolyZonotope.linCombGI halfUp addUp subUp pZ₁ pZ₂ i j)
    (PolyZonotope.linCombGI halfDown addDown subDown pZ₁ pZ₂ i j)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

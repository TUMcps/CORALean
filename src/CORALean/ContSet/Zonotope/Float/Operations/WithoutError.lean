module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# A zonotope without its error box

The center and the generators with the error box `0`: what CORA.cpp stores, whose box the
wrapping-free reachability adds up.

## Inputs
* `Z` – zonotope

## Output
* zonotope with the error box `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The center and the generators alone. -/
def Zonotope.withoutError (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  { Z with I_error := ⟨fun _ => zero, fun _ => zero⟩ }

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

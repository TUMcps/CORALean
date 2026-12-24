module

public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# An error box as a zonotope

No generators, the center `0` and the error box `I`: added to a zonotope it widens the error box
alone, the center and the generators keep their floats.

## Inputs
* `I` – box

## Output
* zonotope of the error box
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

/-- The zonotope of an error box: center `0`, no generators. -/
def Zonotope.ofError (I : Interval (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  ⟨0, fun _ => zero, Fin.elim0, I⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

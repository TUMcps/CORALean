module

public import CORALean.ContSet.Zonotope.Float.Operations.OfEntryBounds

@[expose] public section

/-!
# `Zonotope.divRows`, the rows of a zonotope divided by positive numbers

The set `S⁻¹ Z` for `S = diag s`: every row of the center, the generators and the error box over its
`sᵢ`, rounded both ways. Powers of two divide exactly, and the error box stays the divided one.

## Inputs
* `s` – positive divisors of the rows
* `Z` – zonotope

## Output
* zonotope enclosing the divided points
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `S⁻¹ Z` for `S = diag s`, `s` positive. -/
def Zonotope.divRows (s : Vec 𝕋 n) (Z : Zonotope (Vec 𝕋 n)) : Zonotope (Vec 𝕋 n) :=
  Zonotope.ofEntryBounds (fun i => divDown (Z.c i) (s i)) (fun i => divUp (Z.c i) (s i))
    (fun i k => divDown (Z.G k i) (s i)) (fun i k => divUp (Z.G k i) (s i))
    ⟨fun i => divDown (Z.I_error.inf i) (s i), fun i => divUp (Z.I_error.sup i) (s i)⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

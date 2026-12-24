module

public import CORALean.ContSet.PolyZonotope.Float.Operations.RmId

@[expose] public section

/-!
# Removal of unread factors out of a list

The factors of `S` whose exponent row is zero are removed, such as the replaced factors after
`subs`; the others stay, also those that no generator reads. `compactFactors` removes every unread
factor.

## Inputs
* `pZ` – polynomial zonotope
* `S` – factors that may go

## Output
* the set without these factors
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `pZ` without the factors of `S` that no generator reads. -/
def PolyZonotope.rmUnused (pZ : PolyZonotope (Vec 𝕋 n)) (S : Finset (Fin pZ.p)) :
    PolyZonotope (Vec 𝕋 n) :=
  pZ.rmId (S.filter fun k => ∀ l, pZ.E k l = 0)
variable [SoundFloatArithmetic 𝕋]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

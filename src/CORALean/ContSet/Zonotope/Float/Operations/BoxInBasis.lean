module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Basic

@[expose] public section

/-!
# `Zonotope.boxInBasis`: the box `c + P [-ρ, ρ]` along a basis

The generators `ρ k P·k` are stored from below and their gaps paid into the box.

## Inputs
* `Z` – zonotope, of which the center and the error box are kept
* `P` – basis, a direction per column
* `ρ` – half-widths

## Output
* zonotope with one generator per direction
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

def Zonotope.boxInBasis (Z : Zonotope (Vec 𝕋 n)) (P : Mat 𝕋 n n) (ρ : Vec 𝕋 n) :
    Zonotope (Vec 𝕋 n) where
  h := n
  c := Z.c
  G := fun k i => mulDown (ρ k) (P i k)
  I_error := Z.I_error.plus (Zonotope.generatorError fun i k =>
    subUp (mulUp (ρ k) (P i k)) (mulDown (ρ k) (P i k)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

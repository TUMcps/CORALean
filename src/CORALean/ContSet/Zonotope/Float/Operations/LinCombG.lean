module

public import CORALean.ContSet.Zonotope.Float.Operations.PairDiff
public import CORALean.ContSet.Zonotope.Float.Operations.PairSum

@[expose] public section

/-!
# The whole generator matrix of a linear combination, at one rounding

Split out of `LinComb.lean` (issue #62): `linCombGDiff` calls this at both
roundings, and `Theorems/LinCombOuter.lean` reads it directly, both outside
this file.

## Inputs
* `hf` – directed half
* `add` – addition rounding
* `sub` – subtraction rounding
* `Z₁` – first zonotope
* `Z₂` – second zonotope

## Output
* generator matrix at one rounding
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

/-- The whole generator matrix at one rounding: the two paired blocks and the
generator spanning the half-difference of the centers. -/
def Zonotope.linCombG (hf : 𝕋 → 𝕋) (add sub : 𝕋 → 𝕋 → 𝕋) (Z₁ Z₂ : Zonotope (Vec 𝕋 n)) :
    Mat 𝕋 n (Z₁.h + Z₂.h + 1) :=
  fun i => Fin.append
    (Fin.append (Zonotope.pairSum hf add (fun j => Z₁.G j i) (fun j => Z₂.G j i))
      (Zonotope.pairDiff hf sub (fun j => Z₁.G j i) (fun j => Z₂.G j i)))
    (fun _ : Fin 1 => hf (sub (Z₁.c i) (Z₂.c i)))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

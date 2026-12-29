module

public import CORALean.ContSet.SpectraShadow.Float.Operations.ContainsCertified

@[expose] public section

/-!
# Points of a spectrahedral shadow, each proved by exact variables

CORA.cpp's center and random points of a shadow while its programs are checked: only given if every
one of them is proved at most `reach` from the shadow (`SpectraShadow.containsCertified`).

## Inputs
* `S` – spectrahedral shadow
* `H` – the linear rows of its inequality, a hint
* `V` – for each point the solver's proposals for the variables
* `P` – the points
* `reach` – how far a coordinate of a point may lie from the set

## Output
* the points, none if one of them is not proved
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def SpectraShadow.pointsCertified (S : SpectraShadow 𝕋 (Vec 𝕋 n)) (H : HalfspaceRows 𝕋)
    (V : Array (List (Array 𝕋))) (P : Array (Vec 𝕋 n)) (reach : 𝕋) :
    Option (Array (Vec 𝕋 n)) :=
  if (List.range P.size).all fun k =>
      S.containsCertified H (V.getD k []) (P.getD k fun _ => FloatOps.zero) reach
  then some P else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

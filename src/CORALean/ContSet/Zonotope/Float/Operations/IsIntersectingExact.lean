module

public import CORALean.ContSet.Zonotope.Float.Operations.Separates

@[expose] public section

/-!
# `Zonotope.isIntersectingExact`, whether two zonotopes meet, from a linear program

CORA.cpp's exact test: a solver gives the norm `ν` of `c₂ - c₁` in the zonotope with the generators
`[G₁ G₂ tol·I]` and two directions. A norm of at most `1` says that the sets meet; else they are
apart only if one of the directions separates them (`Zonotope.separates`). So a `true` rests on the
solver, and a `false` is proved whatever the solver gave.

## Inputs
* `Z₁` – the first zonotope
* `Z₂` – the second zonotope
* `tol` – how far `Z₂` is enlarged in every coordinate
* `ν` – the solver's norm
* `y₁` – the direction of the norm's program
* `y₂` – the direction of the widest gap

## Output
* false when a direction proves that no point of `Z₁` is within `tol` of a point of `Z₂`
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

def Zonotope.isIntersectingExact [SoundFloatArithmetic 𝕋] [ToRat 𝕋] (Z₁ Z₂ : Zonotope (Vec 𝕋 n))
    (tol ν : 𝕋) (y₁ y₂ : Vec 𝕋 n) : Bool :=
  le ν one || (!Z₁.separates Z₂ tol y₁ && !Z₁.separates Z₂ tol y₂)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

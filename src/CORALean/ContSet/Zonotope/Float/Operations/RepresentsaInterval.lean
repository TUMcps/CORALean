module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.Global.Float.Interfaces

@[expose] public section

/-!
# `Zonotope.representsaInterval`: whether a zonotope is a box

CORA's `representsa(Z, 'interval')` at tolerance 0: every generator has at most one nonzero entry.
The stored numbers are decoded to ℚ (`ToRat`) and compared there.

## Inputs
* `Z` – float zonotope

## Output
* true when every generator lies on one axis
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every generator has at most one nonzero entry. -/
def Zonotope.representsaInterval (Z : Zonotope (Vec 𝕋 n)) : Bool :=
  (List.finRange Z.h).all fun k => (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (i = j ∨ ToRat.toRat (Z.G k i) = 0 ∨ ToRat.toRat (Z.G k j) = 0 : Bool)

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

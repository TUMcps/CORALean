module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZono
public import CORALean.ContSet.Zonotope.Float.Zonotope

@[expose] public section

/-!
# `LinearSys.VerifyZono.zonotope`

The set `⟨c, G⟩` plus the box of radius `r` as a zonotope: the generators in their order, the box as
the error box.

## Inputs
* `Z` – set of the proven linear reach

## Output
* the zonotope with an error box
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `⟨c, G⟩` with the error box `[-r, r]`. -/
def LinearSys.VerifyZono.zonotope (Z : LinearSys.VerifyZono 𝕋 q) : Zonotope (Vec 𝕋 q) :=
  let G := Z.G.toArray
  ⟨G.size, Z.c, fun j => G[j], ⟨-Z.r, Z.r⟩⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

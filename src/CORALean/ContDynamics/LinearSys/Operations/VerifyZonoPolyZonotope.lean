module

public import CORALean.ContDynamics.LinearSys.Definitions.VerifyZono
public import CORALean.ContSet.PolyZonotope.Float.PolyZonotope

@[expose] public section

/-!
# `LinearSys.VerifyZono.polyZonotope`, a zonotope with a box as a polynomial zonotope

The first generators get the monomials of the exponent matrix `E`, the others stay independent, the
box is the error box. For the sets of a run, whose first generators are those of its initial set.

## Inputs
* `Z` – float zonotope with a box
* `E` – exponents, one column per dependent generator

## Output
* the polynomial zonotope; a missing generator is `0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {q r h : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `⟨c, G₁..G_h, E, G_{h+1}.., ± r⟩`. -/
def LinearSys.VerifyZono.polyZonotope (Z : LinearSys.VerifyZono 𝕋 q) (E : Fin r → Fin h → ℕ) :
    PolyZonotope (Vec 𝕋 q) where
  p := r
  h := h
  q := (Z.G.drop h).length
  c := Z.c
  G := fun l => Z.G.getD l fun _ => zero
  E := E
  GI := fun j => (Z.G.drop h).get j
  I_error := ⟨-Z.r, Z.r⟩

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

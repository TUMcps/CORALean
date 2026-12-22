module

public import CORALean.ContSet.HPolytope.Float.Operations.Basic

@[expose] public section

/-!
# `HPolytope.firstEquality?`

The hyperplane `aᵀx = b` of the first equality row of a polytope, for the guards that are a
hyperplane cut by inequalities. `HPolytope.hyperplane?` asks for a bare hyperplane.

## Inputs
* `P` – polytope

## Output
* the normal and the offset, none without an equality row or with an error box
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The normal and the offset of the first equality row. -/
def HPolytope.firstEquality? (P : HPolytope 𝕋 (Vec 𝕋 n)) : Option (Vec 𝕋 n × 𝕋) :=
  if h : P.isErrFree = true ∧ 0 < P.me then some (P.Ae ⟨0, h.2⟩, P.be ⟨0, h.2⟩) else none

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

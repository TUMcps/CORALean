module

public import CORALean.ContSet.ZonoBundle.Float.Operations.Materialise
public import CORALean.ContSet.Zonotope.Float.Theorems.Basic

@[expose] public section

/-!
# The stored bundle is the bundle

`ZonoBundle.materialise` changes only what running a definition costs.

## Inputs
* `zB` – float zonotope bundle

## Hypotheses
* none

## Conclusion
* the stored bundle is `zB`
-/

-- Authors:       Claude Opus 5
-- Written:       07-September-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

@[simp] theorem ZonoBundle.materialise_eq (zB : ZonoBundle (Vec 𝕋 n)) :
    zB.materialise = zB := by
  simp [ZonoBundle.materialise]

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

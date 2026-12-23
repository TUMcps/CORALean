module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `DynExpr.same`: two trees of the same shape

Whether two trees are the same operation by operation, their constants equal as numbers. The same
function written in another way is not recognized.

## Inputs
* none

## Output
* whether they are certainly the same
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The trees agree in every node, constants as numbers. -/
def DynExpr.same : DynExpr 𝕋 → DynExpr 𝕋 → Bool
  | .zero, .zero | .one, .one => true
  | .const c, .const d => le c d && le d c
  | .x i, .x j | .u i, .u j => i == j
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d
  | .div a b, .div c d => same a c && same b d
  | .neg a, .neg c | .sin a, .sin c | .cos a, .cos c | .exp a, .exp c | .sqrt a, .sqrt c
  | .log a, .log c | .tan a, .tan c | .atan a, .atan c => same a c
  | .pow a k, .pow c l => same a c && k == l
  | _, _ => false

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

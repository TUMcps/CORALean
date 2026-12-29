module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr

@[expose] public section

/-!
# An expression and everything below it

Every expression that an expression is made of, itself first.

## Inputs
* none

## Output
* for an expression the list of its parts
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.parts : DynExpr 𝕋 → List (DynExpr 𝕋)
  | .add a b => .add a b :: (parts a ++ parts b)
  | .sub a b => .sub a b :: (parts a ++ parts b)
  | .mul a b => .mul a b :: (parts a ++ parts b)
  | .div a b => .div a b :: (parts a ++ parts b)
  | .neg a => .neg a :: parts a
  | .sin a => .sin a :: parts a
  | .cos a => .cos a :: parts a
  | .exp a => .exp a :: parts a
  | .sqrt a => .sqrt a :: parts a
  | .log a => .log a :: parts a
  | .tan a => .tan a :: parts a
  | .atan a => .atan a :: parts a
  | .pow a k => .pow a k :: parts a
  | f => [f]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

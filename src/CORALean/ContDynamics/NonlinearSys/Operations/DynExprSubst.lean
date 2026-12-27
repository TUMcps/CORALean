module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr

@[expose] public section

/-!
# Trees for the variables of a tree

The tree with a tree put in for each state and each input: the composition of a field with a map of
its variables, as the state-space form of a model with a memory needs it.

## Inputs
* `gx` – the tree of each state
* `gu` – the tree of each input

## Output
* the composed tree
-/

-- Authors:       Claude Opus 5.6
-- Written:       27-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

variable {𝕋 : Type}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The tree with `gx i` for the state `i` and `gu j` for the input `j`. -/
def DynExpr.subst (gx gu : Nat → DynExpr 𝕋) : DynExpr 𝕋 → DynExpr 𝕋
  | .zero => .zero
  | .one => .one
  | .const c => .const c
  | .x i => gx i
  | .u j => gu j
  -- the operations keep their place
  | .add a b => .add (subst gx gu a) (subst gx gu b)
  | .sub a b => .sub (subst gx gu a) (subst gx gu b)
  | .mul a b => .mul (subst gx gu a) (subst gx gu b)
  | .div a b => .div (subst gx gu a) (subst gx gu b)
  | .neg a => .neg (subst gx gu a)
  | .sin a => .sin (subst gx gu a)
  | .cos a => .cos (subst gx gu a)
  | .exp a => .exp (subst gx gu a)
  | .sqrt a => .sqrt (subst gx gu a)
  | .log a => .log (subst gx gu a)
  | .tan a => .tan (subst gx gu a)
  | .atan a => .atan (subst gx gu a)
  | .pow a k => .pow (subst gx gu a) k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

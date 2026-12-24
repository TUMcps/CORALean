module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# Trees with a value and a box everywhere

Whether every operation of a tree has a value on all of its operands, by the tree alone. Then
`DynExpr.encloseFloat` encloses the tree over any boxes, so it is an interval extension without a
condition. A quotient is taken by a constant only, whose sign the scalar's strict order certifies;
the exponential needs the scalar's own, as `DynExpr.IsInDomain` does.

## Inputs
* none

## Output
* true when no operation can leave its domain
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Every operation has a value and a box everywhere: no logarithm, tangent or negative power, and
a quotient only by a constant that is not zero. -/
def DynExpr.isTotal : DynExpr 𝕋 → Bool
  | .zero | .one | .const _ | .x _ | .u _ => true
  | .add a b | .sub a b | .mul a b => isTotal a && isTotal b
  | .neg a | .sin a | .cos a | .sqrt a | .atan a => isTotal a
  | .exp a => (elemOverride (𝕋 := 𝕋)).isSome && isTotal a
  | .div a (.const c) => isTotal a && (ltStrict FloatOps.zero c || ltStrict c FloatOps.zero)
  | .div _ _ | .log _ | .tan _ => false
  | .pow a k => isTotal a && decide (0 ≤ k)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

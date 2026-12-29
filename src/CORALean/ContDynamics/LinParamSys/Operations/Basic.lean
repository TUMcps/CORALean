module

public import CORALean.ContSet.Zonotope.Float.Operations.Basic
public import CORALean.ContSet.Zonotope.Float.Operations.CartProd

@[expose] public section

/-!
# `ContDynamics/LinParamSys/Operations`: small declarations

A set of states with a fixed last coordinate.

One section per declaration, at most five code lines each; alphabetical, after the
sections each one uses (CONTRIBUTING, "Small declarations").
-/


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- ================================  `LinParamSys.extendFloat`  ================================= --
-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---

/-- The points `(x, last)` of the states `x` of a set. -/
def LinParamSys.extendFloat (R : Zonotope (Vec 𝕋 n)) (last : 𝕋) : Zonotope (Vec 𝕋 (n + 1)) :=
  R.cartProd (Zonotope.point fun _ : Fin 1 => last)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

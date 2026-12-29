module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprSame
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprTerms

@[expose] public section

/-!
# `DynExpr.sameFunction`: two trees that are the same function

Whether two trees are certainly the same function: node by node, or as polynomials multiplied out,
or as one operation on operands that are the same functions. `true` is a proof; two ways to write
one function that agree only by another law, as `sin² + cos²` and `1`, are not recognized.

## Inputs
* `n` – dimension
* `m` – number of inputs
* `f` – tree
* `g` – tree

## Output
* whether they are certainly the same function
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.sameFunction (n m : ℕ) (f g : DynExpr 𝕋) : Bool :=
  -- as they are, or their difference without a term
  f.same g || (DynExpr.sub f g).terms n m == some [] || match f, g with
    | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d
    | .div a b, .div c d => sameFunction n m a c && sameFunction n m b d
    | .neg a, .neg c | .sin a, .sin c | .cos a, .cos c | .exp a, .exp c | .sqrt a, .sqrt c
    | .log a, .log c | .tan a, .tan c | .atan a, .atan c => sameFunction n m a c
    | .pow a k, .pow c l => sameFunction n m a c && k == l
    | _, _ => false
termination_by f

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

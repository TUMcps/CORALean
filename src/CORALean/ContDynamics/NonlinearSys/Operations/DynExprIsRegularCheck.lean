module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatEqStored
public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The run-time domain check of a dynamics tree on a box

Whether every operation of the tree is certified smooth on the whole box `X × U`: a divisor's box
and the box of a power with a negative exponent exclude `0`, the box of an argument of `sqrt` and
`log` lies above `0`, a `tan` is certified free of poles, `exp` is the scalar's own. The variables
are the system's, and the coefficients `DynExpr.diff` writes read back exactly. It reads the boxes
`DynExpr.encloseFloat` computes, and accepts only where they enclose the tree's values and `diff` is
its derivative (`isRegularAt_of_isRegularCheck`, `isInDomain_of_isRegularCheck`).

## Inputs
* `p` – tuning of the interval functions
* `X` – state box
* `U` – input box

## Output
* whether every operation of the tree is certified smooth on the box
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n m : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The box is certified to exclude `0`. -/
@[step_of DynExpr.isRegularCheck]
def step_excludesZero (I : Interval (Vec 𝕋 1)) : Bool :=
  ltStrict FloatOps.zero (I.inf 0) || ltStrict (I.sup 0) FloatOps.zero

/-- The integer `k` is stored exactly as a scalar. -/
@[step_of DynExpr.isRegularCheck]
def step_isExact (𝕋 : Type) [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]
    [ToRat 𝕋] (k : ℕ) : Bool :=
  ToRat.toRat (nsmulUp k (FloatOps.one : 𝕋)) == (k : ℚ)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Whether every operation of the tree is certified smooth on `X × U`. -/
def DynExpr.isRegularCheck (p : ℕ) (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) :
    DynExpr 𝕋 → Bool
  | .zero | .one | .const _ => true
  | .x i => i < n
  | .u j => j < m
  | .add a b | .sub a b | .mul a b => isRegularCheck p X U a && isRegularCheck p X U b
  | .neg a | .sin a | .cos a | .atan a => isRegularCheck p X U a
  | .exp a => (elemOverride (𝕋 := 𝕋)).isSome && isRegularCheck p X U a
  -- 1. the partial functions, on the boxes of their arguments
  | .div a b => isRegularCheck p X U a && isRegularCheck p X U b
      && step_excludesZero (b.encloseFloat p X U)
  | .sqrt a => isRegularCheck p X U a && ltStrict FloatOps.zero ((a.encloseFloat p X U).inf 0)
      && step_isExact 𝕋 2
  | .log a => isRegularCheck p X U a && ltStrict FloatOps.zero ((a.encloseFloat p X U).inf 0)
  | .tan a => isRegularCheck p X U a && ((Interval.tan p (a.encloseFloat p X U)).lo 0).isSome
      && ((Interval.tan p (a.encloseFloat p X U)).hi 0).isSome
  -- 2. a negative power divides by the positive one
  | .pow a k => isRegularCheck p X U a && step_isExact 𝕋 k.natAbs
      && (decide (0 ≤ k) || step_excludesZero (Interval.power (a.encloseFloat p X U) (-k).toNat))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

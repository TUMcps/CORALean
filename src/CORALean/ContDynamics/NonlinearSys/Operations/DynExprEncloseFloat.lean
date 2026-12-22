module

public import CORALean.ContDynamics.NonlinearSys.Definitions.DynExpr
public import CORALean.ContSet.Interval.Float.Operations.Atan
public import CORALean.ContSet.Interval.Float.Operations.Basic
public import CORALean.ContSet.Interval.Float.Operations.Cos
public import CORALean.ContSet.Interval.Float.Operations.Log
public import CORALean.ContSet.Interval.Float.Operations.Materialise
public import CORALean.ContSet.Interval.Float.Operations.Point
public import CORALean.ContSet.Interval.Float.Operations.Power
public import CORALean.ContSet.Interval.Float.Operations.Sin
public import CORALean.ContSet.Interval.Float.Operations.Sqrt
public import CORALean.ContSet.Interval.Float.Operations.Tan
public import CORALean.ContSet.Interval.Float.Operations.Times
public import CORALean.Global.Float.LogDownPos
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The oracle's range of a dynamics tree over a box

The interval natural extension of the tree over the boxes `X` of the states and `U` of the
inputs: each node is the interval operation of its operands' ranges, the elementary functions
tuned by `p`. A variable outside the boxes is `0`; a `tan` not certified bounded poisons its range
with a NaN (`0 / 0`), which no interval operation absorbs; a negative power is the reciprocal of
the positive one. Within the tree's domain (`DynExpr.IsInDomain`) it holds the tree's value
(`encloseFloat_mem_of_isInDomain`). `@[csimp]` swaps in `step_encloseFloatStored` for what runs.

## Inputs
* `n` – the number of states
* `m` – the number of inputs
* `p` – the tuning of the elementary functions
* `X` – the box of the states
* `U` – the box of the inputs

## Output
* the range of the tree, a box of dimension 1
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The same boxes with every node's box stored, what runs: an interval operation reads the ends of
its operands several times, so unstored boxes cost exponentially in the depth of the tree. -/
@[step_of DynExpr.encloseFloat]
def DynExpr.step_encloseFloatStored {n m : Nat} (p : Nat) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) : DynExpr 𝕋 → Interval (Vec 𝕋 1)
  | .zero => Interval.point fun _ => FloatOps.zero
  | .one => Interval.point fun _ => FloatOps.one
  | .const c => Interval.point fun _ => c
  | .x i => if h : i < n then ⟨fun _ => X.inf ⟨i, h⟩, fun _ => X.sup ⟨i, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  | .u j => if h : j < m then ⟨fun _ => U.inf ⟨j, h⟩, fun _ => U.sup ⟨j, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  | .add a b => (Interval.plus (step_encloseFloatStored p X U a)
      (step_encloseFloatStored p X U b)).materialise
  | .sub a b => (Interval.minus (step_encloseFloatStored p X U a)
      (step_encloseFloatStored p X U b)).materialise
  | .mul a b => (Interval.times (step_encloseFloatStored p X U a)
      (step_encloseFloatStored p X U b)).materialise
  | .div a b => (Interval.rdivide (step_encloseFloatStored p X U a)
      (step_encloseFloatStored p X U b)).materialise
  | .neg a => (Interval.uminus (step_encloseFloatStored p X U a)).materialise
  | .sin a => (Interval.sin p (step_encloseFloatStored p X U a)).materialise
  | .cos a => (Interval.cos p (step_encloseFloatStored p X U a)).materialise
  | .exp a => (Interval.exp p (step_encloseFloatStored p X U a)).materialise
  | .sqrt a => (Interval.sqrt p (step_encloseFloatStored p X U a)).materialise
  | .log a =>
    let A := step_encloseFloatStored p X U a
    (⟨fun i => logDownPos p p (A.inf i), fun i => logUp p p (A.sup i)⟩ :
      Interval (Vec 𝕋 1)).materialise
  | .atan a => (Interval.atan p p (step_encloseFloatStored p X U a)).materialise
  | .tan a =>
    let E := Interval.tan p (step_encloseFloatStored p X U a)
    (⟨fun _ => (E.lo 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero),
      fun _ => (E.hi 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero)⟩ :
      Interval (Vec 𝕋 1)).materialise
  | .pow a k =>
    if 0 ≤ k then (Interval.power (step_encloseFloatStored p X U a) k.toNat).materialise
    else (Interval.rdivide (Interval.point fun _ => FloatOps.one)
      (Interval.power (step_encloseFloatStored p X U a) (-k).toNat).materialise).materialise


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The interval natural extension of the tree over the boxes `X`, `U`, with the elementary
functions tuned by `p`; the result is a box of dimension 1. -/
def DynExpr.encloseFloat {n m : Nat} (p : Nat) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) : DynExpr 𝕋 → Interval (Vec 𝕋 1)
  | .zero => Interval.point fun _ => FloatOps.zero
  | .one => Interval.point fun _ => FloatOps.one
  | .const c => Interval.point fun _ => c
  | .x i => if h : i < n then ⟨fun _ => X.inf ⟨i, h⟩, fun _ => X.sup ⟨i, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  | .u j => if h : j < m then ⟨fun _ => U.inf ⟨j, h⟩, fun _ => U.sup ⟨j, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  | .add a b => Interval.plus (encloseFloat p X U a) (encloseFloat p X U b)
  | .sub a b => Interval.minus (encloseFloat p X U a) (encloseFloat p X U b)
  | .mul a b => Interval.times (encloseFloat p X U a) (encloseFloat p X U b)
  | .div a b => Interval.rdivide (encloseFloat p X U a) (encloseFloat p X U b)
  | .neg a => Interval.uminus (encloseFloat p X U a)
  | .sin a => Interval.sin p (encloseFloat p X U a)
  | .cos a => Interval.cos p (encloseFloat p X U a)
  | .exp a => Interval.exp p (encloseFloat p X U a)
  | .sqrt a => Interval.sqrt p (encloseFloat p X U a)
  -- `logDown` is a bound from above `1` only, `logDownPos` at every positive end
  | .log a =>
    let A := encloseFloat p X U a
    ⟨fun i => logDownPos p p (A.inf i), fun i => logUp p p (A.sup i)⟩
  | .atan a => Interval.atan p p (encloseFloat p X U a)
  -- 1. a `tan` not certified bounded poisons its box with a NaN, which no interval op absorbs
  | .tan a =>
    let E := Interval.tan p (encloseFloat p X U a)
    ⟨fun _ => (E.lo 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero),
      fun _ => (E.hi 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero)⟩
  -- 2. a negative exponent is the reciprocal of the positive power
  | .pow a k =>
    if 0 ≤ k then Interval.power (encloseFloat p X U a) k.toNat
    else Interval.rdivide (Interval.point fun _ => FloatOps.one)
      (Interval.power (encloseFloat p X U a) (-k).toNat)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

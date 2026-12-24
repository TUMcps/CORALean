module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat

@[expose] public section

/-!
# `encloseFloat` on tables of trees, every sine and cosine of an argument enclosed once

The derivative trees of a plant repeat a few arguments of `sin` and `cos` many times over, and their
enclosure is by far the costliest node. `encloseRowsFloat` encloses the two of every argument first
and looks them up; the replies are those of `encloseFloat` (`encloseRowsFloat_eq`).

## Inputs
* `n` – number of states
* `m` – number of inputs
* `p` – depth of the elementary functions
* `X` – state box
* `U` – input box
* `T` – rows of trees

## Output
* the box of every tree, as `DynExpr.encloseFloat` gives it
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The trees are the same and hold no constant: equal numbers need not be equal floats, so a tree
with one is never taken for another. -/
@[step_of DynExpr.encloseRowsFloat]
def DynExpr.step_identical {𝕋 : Type} : DynExpr 𝕋 → DynExpr 𝕋 → Bool
  | .zero, .zero | .one, .one => true
  | .x i, .x j | .u i, .u j => i == j
  | .add a b, .add c d | .sub a b, .sub c d | .mul a b, .mul c d
  | .div a b, .div c d => step_identical a c && step_identical b d
  | .neg a, .neg c | .sin a, .sin c | .cos a, .cos c | .exp a, .exp c | .sqrt a, .sqrt c
  | .log a, .log c | .tan a, .tan c | .atan a, .atan c => step_identical a c
  | .pow a k, .pow c l => step_identical a c && k == l
  | _, _ => false

/-- The arguments of `sin` and `cos` in the tree, added to `args` without repetitions. -/
@[step_of DynExpr.encloseRowsFloat]
def DynExpr.step_trigArgs {𝕋 : Type} (args : List (DynExpr 𝕋)) : DynExpr 𝕋 → List (DynExpr 𝕋)
  | .add a b | .sub a b | .mul a b | .div a b => step_trigArgs (step_trigArgs args a) b
  | .neg a | .exp a | .sqrt a | .log a | .tan a | .atan a | .pow a _ => step_trigArgs args a
  | .sin a | .cos a =>
    let rest := step_trigArgs args a
    if rest.any (step_identical a) then rest else a :: rest
  | _ => args

/-- `encloseFloat` with the sines and cosines of `table`, `(argument, sin, cos)`, looked up. -/
@[step_of DynExpr.encloseRowsFloat]
def DynExpr.step_encloseCached {n m : Nat} (p : Nat) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m))
    (table : List (DynExpr 𝕋 × Interval (Vec 𝕋 1) × Interval (Vec 𝕋 1))) :
    DynExpr 𝕋 → Interval (Vec 𝕋 1)
  | .zero => Interval.point fun _ => FloatOps.zero
  | .one => Interval.point fun _ => FloatOps.one
  | .const c => Interval.point fun _ => c
  | .x i => if h : i < n then ⟨fun _ => X.inf ⟨i, h⟩, fun _ => X.sup ⟨i, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  | .u j => if h : j < m then ⟨fun _ => U.inf ⟨j, h⟩, fun _ => U.sup ⟨j, h⟩⟩
    else Interval.point fun _ => FloatOps.zero
  -- every other node as `encloseFloat` computes it, on stored boxes
  | .add a b => (Interval.plus (step_encloseCached p X U table a)
      (step_encloseCached p X U table b)).materialise
  | .sub a b => (Interval.minus (step_encloseCached p X U table a)
      (step_encloseCached p X U table b)).materialise
  | .mul a b => (Interval.times (step_encloseCached p X U table a)
      (step_encloseCached p X U table b)).materialise
  | .div a b => (Interval.rdivide (step_encloseCached p X U table a)
      (step_encloseCached p X U table b)).materialise
  | .neg a => (Interval.uminus (step_encloseCached p X U table a)).materialise
  -- the two looked up, or computed where the argument is not in the table
  | .sin a => match table.find? fun t => step_identical t.1 a with
    | some t => t.2.1
    | none => (Interval.sin p (step_encloseCached p X U table a)).materialise
  | .cos a => match table.find? fun t => step_identical t.1 a with
    | some t => t.2.2
    | none => (Interval.cos p (step_encloseCached p X U table a)).materialise
  | .exp a => (Interval.exp p (step_encloseCached p X U table a)).materialise
  | .sqrt a => (Interval.sqrt p (step_encloseCached p X U table a)).materialise
  | .log a =>
    let A := step_encloseCached p X U table a
    (⟨fun i => logDownPos p p (A.inf i), fun i => logUp p p (A.sup i)⟩ :
      Interval (Vec 𝕋 1)).materialise
  -- an unbounded tangent stays a NaN box
  | .atan a => (Interval.atan p p (step_encloseCached p X U table a)).materialise
  | .tan a =>
    let E := Interval.tan p (step_encloseCached p X U table a)
    (⟨fun _ => (E.lo 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero),
      fun _ => (E.hi 0).getD (FloatOps.divUp FloatOps.zero FloatOps.zero)⟩ :
      Interval (Vec 𝕋 1)).materialise
  | .pow a k =>
    if 0 ≤ k then (Interval.power (step_encloseCached p X U table a) k.toNat).materialise
    else (Interval.rdivide (Interval.point fun _ => FloatOps.one)
      (Interval.power (step_encloseCached p X U table a) (-k).toNat).materialise).materialise


-- =====================================  MAIN DEFINITION  ====================================== --

def DynExpr.encloseRowsFloat {n m : Nat} (p : Nat) (X : Interval (Vec 𝕋 n))
    (U : Interval (Vec 𝕋 m)) (T : Array (Array (DynExpr 𝕋))) :
    Array (Array (Interval (Vec 𝕋 1))) :=
  -- 1. the arguments of all sines and cosines, each once
  let args := T.foldl (fun a row => row.foldl DynExpr.step_trigArgs a) []
  -- 2. their two boxes each
  let table := args.map fun a =>
    let A := DynExpr.step_encloseCached p X U [] a
    (a, (Interval.sin p A).materialise, (Interval.cos p A).materialise)
  -- 3. every tree, with the table
  T.map (·.map (DynExpr.step_encloseCached p X U table))

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

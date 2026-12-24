module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseRowsFloat
public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprIsRegularCheck
public import CORALean.ContDynamics.NonlinearSys.Theorems.DynExprEncloseFloatEqStored
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# The oracle's model of a field given as dynamics trees

The `FloatHessModel` the oracle evaluates for the field `f` (`nonlinearSys.*`,
`neurNetContrSys.reach`): each component's tree over the boxes for the field, its first derivatives
(`DynExpr.diff`) for the Jacobian boxes and its second derivatives for the Hessian boxes, every tree
by `DynExpr.encloseFloat`. The entries `(a, b)` and `(b, a)` of a Hessian are one tree,
differentiated by the lower variable first: that keeps the boxes narrow. Tables are indexed by the
variables, inputs after states. The model holds on a box (`dom`) where every one of these trees
passes `DynExpr.isRegularCheck`: it refuses a box on which the field, its Jacobian or its Hessian
leaves the domain of a division, `tan`, `log`, `sqrt` or a negative power.

## Inputs
* `p` – the tuning of the elementary functions
* `n` – the number of states
* `m` – the number of inputs
* `f` – the tree of each component

## Output
* the model of the field, its Jacobian, its Hessian and the boxes it holds on
-/

-- Authors:       Claude Opus 5.5
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The `FloatHessModel` of the field `f`: its tree evaluated for the field, its first and its
second derivatives for the Jacobian and Hessian boxes. Each call evaluates every entry once. -/
def NonlinearSys.dynModelFloat (p n m : Nat) (f : Fin n → DynExpr 𝕋) :
    NonlinearSys.FloatHessModel 𝕋 n m :=
  -- 1. the derivative trees, built once, as tables indexed by the variables
  let d1 : Array (Array (DynExpr 𝕋)) :=
    Array.ofFn fun (i : Fin n) => Array.ofFn fun (a : Fin (n + m)) => (f i).diff n a
  -- the Hessian is symmetric (`eval_diff_diff_comm`): the lower variable differentiates first
  let d2 : Array (Array (Array (DynExpr 𝕋))) := d1.map fun row =>
    Array.ofFn fun (a : Fin (n + m)) => Array.ofFn fun (b : Fin (n + m)) =>
      (row.getD ↑(min a b) .zero).diff n ↑(max a b)
  -- 2. the boxes of rows of trees over `X`, `U`, and an entry of a row of boxes
  let evalRows := fun (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m))
      (T : Array (Array (DynExpr 𝕋))) => DynExpr.encloseRowsFloat p X U T
  let entry := fun (r : Array (Interval (Vec 𝕋 1))) (j : Nat) =>
    r.getD j (Interval.point fun _ => FloatOps.zero)
  -- 3. the model: each field evaluates its table once per call, on the stored boxes
  { f := fun X U =>
      let X := X.materialise; let U := U.materialise
      let r := (evalRows X U #[Array.ofFn f]).getD 0 #[]
      ⟨fun i => (entry r i).inf 0, fun i => (entry r i).sup 0⟩
    jacX := fun X U =>
      let X := X.materialise; let U := U.materialise
      let T := evalRows X U d1
      ⟨fun i j => (entry (T.getD i #[]) j).inf 0, fun i j => (entry (T.getD i #[]) j).sup 0⟩
    -- the input columns come after the `n` state columns
    jacU := fun X U =>
      let X := X.materialise; let U := U.materialise
      let T := evalRows X U d1
      ⟨fun i j => (entry (T.getD i #[]) (n + j)).inf 0,
        fun i j => (entry (T.getD i #[]) (n + j)).sup 0⟩
    -- the Hessian box of component `i` over the joint variables
    hess := fun X U i =>
      let X := X.materialise; let U := U.materialise
      let T := evalRows X U (d2.getD i #[])
      ⟨fun a b => (entry (T.getD a #[]) b).inf 0, fun a b => (entry (T.getD a #[]) b).sup 0⟩
    -- 4. the boxes it holds on: every tree smooth on them
    dom := fun X U =>
      let X := X.materialise; let U := U.materialise
      let ok := DynExpr.isRegularCheck p X U
      (Array.ofFn f).all ok && d1.all (·.all ok) && d2.all (·.all (·.all ok)) }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

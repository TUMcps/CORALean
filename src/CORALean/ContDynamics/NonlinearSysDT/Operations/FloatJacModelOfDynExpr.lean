module

public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprDiff
public import CORALean.ContDynamics.NonlinearSys.Operations.DynExprEncloseFloat
public import CORALean.ContDynamics.NonlinearSysDT.Definitions.FloatJacModel
public import CORALean.ContSet.Interval.Float.Operations.Materialise

@[expose] public section

/-!
# The float model of expression trees

The boxes of the trees and of their derivative trees over the boxes of the state and the input, as
a model with Jacobians. It holds where the trees are certified smooth (`ofDynExpr_enclosesAt`).

## Inputs
* `p` – tuning of the interval functions
* `f` – trees

## Output
* float model with Jacobians
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] {n m r : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The float model of trees: their boxes, and the boxes of their derivative trees, each table
evaluated once per call. -/
def NonlinearSysDT.FloatJacModel.ofDynExpr (p : ℕ) (f : Fin r → DynExpr 𝕋) :
    NonlinearSysDT.FloatJacModel 𝕋 n m r :=
  -- the derivative trees, built once
  let d : Vector (Vector (DynExpr 𝕋) (n + m)) r :=
    Vector.ofFn fun i => Vector.ofFn fun v => (f i).diff n v
  let box := fun (X : Interval (Vec 𝕋 n)) (U : Interval (Vec 𝕋 m)) (e : DynExpr 𝕋) =>
    e.encloseFloat p X U
  { f := fun X U =>
      let X := X.materialise; let U := U.materialise
      (⟨fun i => (box X U (f i)).inf 0, fun i => (box X U (f i)).sup 0⟩ :
        Interval (Vec 𝕋 r)).materialise
    jacX := fun X U =>
      let X := X.materialise; let U := U.materialise
      (⟨fun i j => (box X U d[i][Fin.castAdd m j]).inf 0,
        fun i j => (box X U d[i][Fin.castAdd m j]).sup 0⟩ : Interval (Mat 𝕋 r n)).materialiseMat
    -- the inputs come after the `n` states
    jacU := fun X U =>
      let X := X.materialise; let U := U.materialise
      (⟨fun i j => (box X U d[i][Fin.natAdd n j]).inf 0,
        fun i j => (box X U d[i][Fin.natAdd n j]).sup 0⟩ : Interval (Mat 𝕋 r m)).materialiseMat }

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

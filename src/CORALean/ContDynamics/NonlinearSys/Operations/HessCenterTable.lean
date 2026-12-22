module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.CenterMat

@[expose] public section

/-!
# The centers of the Hessian boxes at a point, as a table

`H` at the linearization point `p`: the center of each box of the model's Hessian over the point
intervals `(x✱, u✱)`. The model's function evaluates its derivative trees at every call, so the
result is stored data, not a function: a function would be evaluated anew for every entry read.

## Inputs
* `fm` – float Hessian model
* `xs` – state point
* `us` – input point

## Output
* the Hessian centers, one matrix per state component
-/

-- Authors:       Claude Sonnet 5.5
-- Written:       11-November-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `H(i)` at `(xs, us)`: the stored centers, one matrix per component. -/
def NonlinearSys.FloatHessModel.hessCenterTable (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (xs : Vec 𝕋 n) (us : Vec 𝕋 m) : Vector (Mat 𝕋 (n + m) (n + m)) n :=
  Vector.ofFn fun i => (fm.hess (Interval.point xs) (Interval.point us) i).centerMat

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

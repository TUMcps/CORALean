module

public import CORALean.ContDynamics.NonlinearSys.Definitions.FloatHessModel
public import CORALean.ContSet.Interval.Float.Operations.CenterMat

@[expose] public section

/-!
# The centers of the Hessian boxes at a point, as a table

`H` at the linearization point `p`: the center of each box of the model's Hessian over the point
intervals `(x✱, u✱)`. The model's function evaluates its derivative trees at every call, so the
result is stored entry by entry: a stored matrix would be a function, evaluated anew at every read.

## Inputs
* `fm` – float Hessian model
* `xs` – state point
* `us` – input point

## Output
* the Hessian centers, by state component, row and column
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `H(i)` at `(xs, us)`: the entries of the centers, stored. -/
def NonlinearSys.FloatHessModel.hessCenterTable (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (xs : Vec 𝕋 n) (us : Vec 𝕋 m) : Vector (Vector (Vector 𝕋 (n + m)) (n + m)) n :=
  Vector.ofFn fun i =>
    let H := fm.hess (Interval.point xs) (Interval.point us) i          -- evaluated once
    Vector.ofFn fun a => Vector.ofFn fun b => H.centerMat a b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

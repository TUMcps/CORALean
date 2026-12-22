module

public import CORALean.ContDynamics.NonlinearSys.Operations.AbstrErrLinFloat
public import CORALean.ContSet.Zonotope.Float.Operations.ReduceAdaptive

@[expose] public section

/-!
# `priv_abstractionError_adaptive` at `'lin'`, repaired, in floats

CORA's `VerrorDyn` for `Rmax` (in absolute coordinates) and `U`, `abstrErrLinFloat` with the
adaptive reductions: at tensor order `3` the set the Hessian maps is `cartProd(reduce(R,'adaptive',
sqrt(redFactor)), U)`, and the sum is reduced by `reduce(…,'adaptive',10*redFactor)`. CORA's
third-order term is misindexed (`abstrErrAdaptiveTensor3Cora2D_counterexample`), so
`abstrErrLinFloat` bounds it by the Hessian's deviation from its value at `p`.

## Inputs
* `fm` – float Hessian model
* `κ` – tensor order
* `A` – state matrix
* `B` – input matrix
* `xs` – state expansion point
* `Rmax` – state set
* `U` – input zonotope
* `redFactor` – reduction factor
* `p` – square root precision

## Output
* the abstraction error zonotope
-/

-- Authors:       Claude Opus 5.5
-- Written:       10-November-2026
-- Last update:   21-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA's `VerrorDyn` at `'lin'` and tensor order `κ` for `Rmax` (absolute) and `U`, its
Hessian read over the box of `Rmax` joined with the linearization point. -/
def NonlinearSys.FloatHessModel.abstrErrAdaptiveFloat (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (κ : ℕ) (A : Mat 𝕋 n n) (B : Mat 𝕋 n m) (xs : Vec 𝕋 n) (Rmax : Zonotope (Vec 𝕋 n))
    (U : Zonotope (Vec 𝕋 m)) (redFactor : 𝕋) (p : ℕ) : Zonotope (Vec 𝕋 n) :=
  fm.abstrErrLinFloat κ A B xs Rmax U
    (fun R => R.reduceAdaptive (sqrtUp p redFactor) p)              -- reduce(R,'adaptive',..)
    (fun V => V.reduceAdaptive (mulUp (nsmulUp 10 one) redFactor) p)  -- 'adaptive',10*rf

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

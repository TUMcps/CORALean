module

public import Batteries.Data.Vector.Lemmas
public import CORALean.ContDynamics.NonlinearSys.Operations.HessCenterTable

@[expose] public section

/-!
# The Hessian table holds the centers of the Hessian boxes

`hessCenterTable` tabulates, once, the centers of the model's Hessian boxes at the point intervals
`(x✱, u✱)`; reading an entry gives that of the center.

## Inputs
* `fm` – float Hessian model
* `xs` – state point
* `us` – input point
* `i` – state component
* `a` – row
* `b` – column

## Hypotheses
* none

## Conclusion
* the entry of the table is that of the center
-/

-- Authors:       Claude Sonnet 5.5, Claude Opus 5.6
-- Written:       11-November-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n m : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

theorem NonlinearSys.FloatHessModel.hessCenterTable_eq (fm : NonlinearSys.FloatHessModel 𝕋 n m)
    (xs : Vec 𝕋 n) (us : Vec 𝕋 m) (i : Fin n) (a b : Fin (n + m)) :
    (((fm.hessCenterTable xs us).get i).get a).get b
      = (fm.hess (Interval.point xs) (Interval.point us) i).centerMat a b := by
  simp [NonlinearSys.FloatHessModel.hessCenterTable]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

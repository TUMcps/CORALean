module

public import CORALean.ContDynamics.NonlinParamSys.Operations.LinearizeSetsFloat

@[expose] public section

/-!
# The linearization of a step over a box of parameters

CORA's expansion point, half a step of the flow from the center of the start set at the centers of
the inputs and the parameters, and `linearizeSetsFloat` there. The box is joined with its center,
which rounding may put outside.

## Inputs
* `fm` – float Hessian model of `f(x, (u, p))`
* `U` – input set
* `P` – parameter box
* `r` – step
* `R` – start set

## Output
* the state `x✱` of the expansion point and the sets of `[∂f/∂x f]` and `∂f/∂u`, or none where the
  model does not hold
-/

-- Authors:       Claude Opus 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n m q : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The expansion point of a step from `R` and the linearization there over the parameters `P`. -/
def NonlinParamSys.linearizeParamFloat (fm : NonlinearSys.FloatHessModel 𝕋 n (m + q))
    (U : Zonotope (Vec 𝕋 m)) (P : Interval (Vec 𝕋 q)) (r : 𝕋) (R : Zonotope (Vec 𝕋 n)) :
    Option (Vec 𝕋 n × Zonotope (Mat 𝕋 n (n + 1)) × Zonotope (Mat 𝕋 n m)) := do
  -- 1. the expansion point
  let ps := P.center
  let us := U.c
  let fc := (fm.f (Interval.point R.c) (Interval.point (Fin.append us ps))).center
  let xs := (Interval.point fun i => addUp (R.c i) (mulUp (half r) (fc i))).materialise.inf
  let P : Interval (Vec 𝕋 q) :=                                     -- P, holding its center too
    ⟨fun i => minimum (P.inf i) (ps i), fun i => maximum (P.sup i) (ps i)⟩
  guard (fm.dom (Interval.point xs) (Interval.append (Interval.point us) P)
    && fm.dom (Interval.point xs) (Interval.point (Fin.append us ps)))
  -- 2. the sets there
  pure (xs, NonlinParamSys.linearizeSetsFloat fm xs us ps P)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

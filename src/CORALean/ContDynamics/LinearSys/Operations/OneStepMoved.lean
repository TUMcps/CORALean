module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.AdmissibleOrderFloat
public import CORALean.ContDynamics.LinearSys.Operations.OneStepFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MoveCenter

@[expose] public section

/-!
# One step from an input set off the origin

The solution of an input set over a step holds the earlier times only if the set holds `0`, so the
center of `U` moves into `u` first (`Zonotope.moveCenter`). `none` if the step is not positive,
    the order below `2` or
not admissible (`LinearSys.IsOrderAdmissibleFloat`), or the error box of `U` leaves
`0` out.

## Inputs
* `sys` – linear system
* `X` – start set
* `U` – input set
* `u` – constant input
* `Δt` – step length
* `η` – Taylor order

## Output
* time-point and time-interval sets of the step
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def LinearSys.oneStepMoved (sys : LinearSys 𝕋 n) (X U : Zonotope (Vec 𝕋 n)) (u : Vec 𝕋 n) (Δt : 𝕋)
    (η : ℕ) : Option (LinearSys.StepSets (Zonotope (Vec 𝕋 n))) :=
  let r := U.moveCenter (some u)
  -- a positive step, an order at which the remainder's bound holds, and `0` in the set
  let nrm := MatExp.normUpperBound (Interval.smul Δt Δt (Interval.point sys.A))
  if ltStrict zero Δt ∧ 2 ≤ η ∧ (MatExp.admissibleOrder nrm η 1).isSome ∧ r.1.isCentered then
    some (sys.oneStepFloat X r.1 (r.2.getD u) Δt η) else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

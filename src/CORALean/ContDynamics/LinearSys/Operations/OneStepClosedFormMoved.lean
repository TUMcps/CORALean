module

public import CORALean.ContDynamics.LinearSys.Operations.OneStepClosedFormFloat
public import CORALean.ContSet.Zonotope.Float.Operations.MoveCenter

@[expose] public section

/-!
# CORA's closed form of one step from an input set off the origin

The solution of an input set over a step holds the earlier times only if the set holds `0`, so the
center of `U` moves into `u` first (`Zonotope.moveCenter`). `none` if the step is not positive,
    the order below `2`, or the error box of `U` leaves
`0` out, or where `LinearSys.oneStepClosedFormFloat` has no answer.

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

def LinearSys.oneStepClosedFormMoved (sys : LinearSys 𝕋 n) (X U : Zonotope (Vec 𝕋 n))
    (u : Vec 𝕋 n) (Δt : 𝕋) (η : ℕ) : Option (LinearSys.StepSets (Zonotope (Vec 𝕋 n))) :=
  let r := U.moveCenter (some u)
  -- a positive step, the order that the correction matrices take, and `0` in the set
  if ltStrict zero Δt ∧ 2 ≤ η ∧ r.1.isCentered then sys.oneStepClosedFormFloat X r.1 (r.2.getD u)
      Δt η else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.ContDynamics.LinearSys.MatExp.Operations.EnergyGrowthOfWeightFloat
public import CORALean.ContDynamics.LinearSys.MatExp.Operations.EnergyWeightFloat

@[expose] public section

/-!
# `MatExp.energyGrowthFloat`, a checked growth bound `c e^{rt}` of `e^{tA}` from an energy weight

The weight `MatExp.energyWeightFloat` proposes for a second-order system at the rate `r`, checked
by `MatExp.energyGrowthOfWeightFloat`, positions and velocities factored apart.

## Inputs
* `A` – float system matrix
* `s` – positive float scales
* `r` – positive float rate

## Output
* `c`, if `A` has the form and the weight is accepted
-/

-- Authors:       Claude Opus 5.5, Claude Opus 5.6
-- Written:       17-November-2026
-- Last update:   23-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def MatExp.energyGrowthFloat (A : Mat 𝕋 n n) (s : Vec 𝕋 n) (r : 𝕋) : Option 𝕋 := do
  let (h, P) ← MatExp.energyWeightFloat A r
  MatExp.energyGrowthOfWeightFloat A s r h P

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

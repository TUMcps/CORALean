module

public import CORALean.Global.Float.Interfaces
public import CORALean.Global.Float.SoundFloatArithmetic
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# The step sizes of every control period of a sampled loop up to the horizon

`tFinal` is cut into `H = ⌊tFinal / dt⌋` whole periods and what is left. The step sizes are given
floats, `δ` those of a whole period and `last` those of the rest, and are taken only if their exact
sums are the period and the rest: doubles such as `0.1` and `0.01` divide no horizon into equal
steps, but the differences `fl((j + 1) h) - fl(j h)` are doubles whose sum is the period exactly.

## Inputs
* `dt` – control period
* `tFinal` – horizon
* `δ` – step sizes of a whole period
* `last` – step sizes of the rest of the horizon, none if there is no rest

## Output
* the step sizes, a list per control period, or none
-/

-- Authors:       Claude Opus 5.6
-- Written:       23-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `H` times `δ`, then `last`, where `δ` sums to `dt` and all of them to `tFinal`. -/
def Reach.periods (dt tFinal : ℚ) (δ last : List 𝕋) : Option (List (List 𝕋)) :=
  let H := ⌊tFinal / dt⌋₊                                          -- whole periods
  let rest := tFinal - H * dt                                      -- exact, below `dt`
  if 0 < dt ∧ 0 ≤ tFinal ∧ (δ.map ToRat.toRat).sum = dt ∧ (last.map ToRat.toRat).sum = rest then
    some (List.replicate H δ ++ if 0 < rest then [last] else [])
  else none

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

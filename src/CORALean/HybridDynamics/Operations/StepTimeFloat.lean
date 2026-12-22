module

public import CORALean.Global.Float.FloatOps
public import CORALean.Global.StepOf
public import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# `stepTimeFloat`

The time `k Δt` of the step `k` of a reach, rounded down and rounded up: `k` as a float by binary
doubling, then one product. At a format that holds `k` exactly this is one rounded product.

## Inputs
* `k` – number of the step
* `Δt` – step size

## Output
* the lower and the upper value of `k Δt`
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- `k` rounded down and rounded up, by binary doubling. -/
@[step_of stepTimeFloat]
def step_natPair : ℕ → 𝕋 × 𝕋
  | 0 => (zero, zero)
  | k + 1 =>
    let h := step_natPair ((k + 1) / 2)                                -- ⌊(k + 1)/2⌋
    let d : 𝕋 × 𝕋 := (addDown h.1 h.1, addUp h.2 h.2)                 -- doubled
    if (k + 1) % 2 = 0 then d else (addDown d.1 one, addUp d.2 one)    -- and one more if odd
termination_by k => k
decreasing_by omega


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `k Δt` rounded down and rounded up. -/
def stepTimeFloat (k : ℕ) (Δt : 𝕋) : 𝕋 × 𝕋 :=
  let n : 𝕋 × 𝕋 := step_natPair k
  (mulDown n.1 Δt, mulUp n.2 Δt)

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

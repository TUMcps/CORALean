module

public import CORALean.ContSet.Taylm.Float.Operations.RangeMul
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The range of a power by repeated squaring

CORA.cpp's `power_by_squares` at an exponent from 0 on: the powers of the two ends, `0` below an
even power where the interval may hold `0`.

## Inputs
* `a` – the interval
* `j` – the exponent

## Output
* the range of the `j`-th power over `a`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- CORA.cpp's `priv_power` at `j ≥ 1`: `x ^ j` by repeated squaring, the result taking the base at
every set bit (the first time as it is), the base squared while bits remain, every product a
range; the first argument bounds the passes. -/
@[step_of Taylm.rangePow]
def Taylm.step_powSquare : ℕ → Option (Interval 𝕋) → Interval 𝕋 → ℕ → Option (Interval 𝕋)
  | 0, r, _, _ => r
  | fuel + 1, r, b, j =>
    if j = 0 then r
    else
      let r' := if j % 2 = 1 then some ((r.map fun r => Taylm.rangeMul r b).getD b) else r
      let b' := if 1 < j then Taylm.rangeMul b b else b
      Taylm.step_powSquare fuel r' b' (j / 2)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- CORA.cpp's `priv_pow` at `j ≥ 0`: `1` at `j = 0`, the powers of the ends for an odd `j`, and for
an even one their smaller (`0` where the range may hold `0`) and their larger. -/
def Taylm.rangePow (a : Interval 𝕋) (j : ℕ) : Interval 𝕋 :=
  let one' : Interval 𝕋 := ⟨one, one⟩
  let lo := (Taylm.step_powSquare j none ⟨a.inf, a.inf⟩ j).getD one'
  let hi := (Taylm.step_powSquare j none ⟨a.sup, a.sup⟩ j).getD one'
  if j = 0 then one'
  else if j % 2 = 1 then ⟨lo.inf, hi.sup⟩
  else ⟨if le zero a.inf || le a.sup zero then minimum lo.inf hi.inf else zero,
    maximum lo.sup hi.sup⟩

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

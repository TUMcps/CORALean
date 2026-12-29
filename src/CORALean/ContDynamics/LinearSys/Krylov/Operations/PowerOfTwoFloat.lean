module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# `2^k` in the arithmetic of the scalar

By doubling `1` or halving it, so no operation of the format beyond these is used; exact within the
range of the scalar.

## Inputs
* `k` – the exponent

## Output
* `2^k` as a scalar
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       28-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `2^k`, exactly within the range of the scalar. -/
def Krylov.powerOfTwoFloat (k : ℤ) : 𝕋 :=
  if 0 ≤ k then (fun x => addUp x x)^[k.toNat] one else half^[(-k).toNat] one

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

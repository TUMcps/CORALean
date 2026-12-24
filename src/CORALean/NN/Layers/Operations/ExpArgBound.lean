module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# A bound of the arguments that `expUp` takes

`2 ^ k / 2` from below by doublings, exact in every format that holds it: the largest argument for
which `expUp k` is proven.

## Inputs
* `k` – the squarings of `expUp`

## Output
* the bound, zero for `k = 0`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def expArgBound (k : ℕ) : 𝕋 := if k = 0 then zero else (fun x => addDown x x)^[k - 1] one

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

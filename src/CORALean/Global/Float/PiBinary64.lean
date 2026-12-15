module

public import CORALean.Global.Float.FloatOps

@[expose] public section

/-!
# Binary64's `π`

The double `π` CORA.cpp computes with (`std::numbers::pi`, its `kPi`), `884279719003555 · 2⁻⁴⁸`:
binary64's `π / 2 = Σ 2⁻ʲ` over the exponents `j` of its bits, doubled, each sum rounded up. Exact
at binary64 and at every wider format; not the real `π`, so a step that takes it is CORA.cpp's
computation, not an enclosure.

## Inputs
* none

## Output
* the double nearest to `π`
-/

-- Authors:       Claude Opus 5.5
-- Written:       15-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def piBinary64 : 𝕋 :=
  -- 1. `π / 2`, its bits summed
  let halfPi := [0, 1, 4, 7, 12, 13, 14, 15, 16, 17, 19, 20, 22, 24, 26, 30, 34, 39, 41, 42, 44,
    48, 49].foldr (fun j s => addUp (half^[j] (one : 𝕋)) s) zero
  -- 2. doubled
  addUp halfPi halfPi

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

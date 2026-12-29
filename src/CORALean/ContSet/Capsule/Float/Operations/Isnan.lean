module

public import CORALean.ContSet.Capsule.Float.Capsule
public import CORALean.Global.Float.NoNaN

@[expose] public section

/-!
# `Capsule.isnan`: whether a stored number of a capsule is a NaN

`false` for a capsule of finite data: CORA answers `false` without looking; this reads the center,
the generator and the radius.

## Inputs
* `C` – capsule

## Output
* whether some stored number is a NaN
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       29-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] [ToRat 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

def Capsule.isnan (C : Capsule 𝕋 n) : Bool :=
  !noNaN (𝕋 := 𝕋) C.c || !noNaN (𝕋 := 𝕋) C.g || ToRat.isNaN C.r

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

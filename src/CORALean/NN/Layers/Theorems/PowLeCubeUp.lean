module

public import CORALean.NN.Layers.Operations.CubeUp
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `cubeUp` is at least the cube

## Inputs
* `x` – the number to cube

## Hypotheses
* none

## Conclusion
* `x³` is at most `cubeUp x`
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =======================================  MAIN THEOREM  ======================================= --

theorem pow_le_cubeUp (x : 𝕋) : -- --- CONCL ---
    toReal x ^ 3 ≤ toReal (cubeUp x) := by -- --- PROOF ---
  unfold cubeUp
  rw [toReal_maximum]
  rcases le_total 0 (toReal x) with hx | hx
  · have h1 := mul_le_mulUp x x
    have h2 := mul_le_mulUp (mulUp x x) x
    refine le_trans ?_ (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right h1 hx]
  · have h1 := mulDown_le_mul x x
    have h2 := mul_le_mulUp (mulDown x x) x
    refine le_trans ?_ (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonpos_right h1 hx]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

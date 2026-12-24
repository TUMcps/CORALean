module

public import CORALean.NN.Layers.Operations.CubeDown
public import CORALean.Global.Float.SoundFloatArithmetic

@[expose] public section

/-!
# `cubeDown` is at most the cube

## Inputs
* `x` – the number to cube

## Hypotheses
* none

## Conclusion
* `cubeDown x` is at most `x³`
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

theorem cubeDown_le_pow (x : 𝕋) : -- --- CONCL ---
    toReal (cubeDown x) ≤ toReal x ^ 3 := by -- --- PROOF ---
  unfold cubeDown
  rw [toReal_minimum]
  rcases le_total 0 (toReal x) with hx | hx
  · have h1 := mulDown_le_mul x x
    have h2 := mulDown_le_mul (mulDown x x) x
    refine le_trans (min_le_left _ _) ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 hx]
  · have h1 := mul_le_mulUp x x
    have h2 := mulDown_le_mul (mulUp x x) x
    refine le_trans (min_le_right _ _) ?_
    nlinarith [mul_le_mul_of_nonpos_right h1 hx]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

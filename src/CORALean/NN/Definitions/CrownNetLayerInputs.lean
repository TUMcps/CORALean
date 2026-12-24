module

public import CORALean.NN.Definitions.CrownNetTraces

@[expose] public section

/-!
# The inputs of a chain's ReLU layers at a point

What the recorded bounds of a chain (`CrownNet.layerBounds`) are bounds of.

## Inputs
* none

## Output
* per ReLU layer its input at the point, the neurons carried on included
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def CrownNet.layerInputs :
    {n k : ℕ} → CrownNet 𝕋 n k → Vec ℝ n → List (Array ℝ)
  | _, _, .nil, _ => []
  | _, _, .linear W b rest, x =>
    rest.layerInputs fun i => ∑ j, toReal (W i j) * x j + toReal (b i)
  | _, _, .act p _ _ _ _ _ _ rest, x =>
    Array.ofFn x :: rest.layerInputs fun i => Real.reluUnless (p i) (x i)
  | _, _, .split _ rest, x => rest.layerInputs x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

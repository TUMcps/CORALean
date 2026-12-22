module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Definitions.ReluUnless

@[expose] public section

/-!
# What a recorded ReLU chain says of an input

`F.Traces x y`: read with exact ReLUs, the neurons carried on as they are, the chain `F` maps `x` to
`y`, and on the way the input of every ReLU lies in its recorded bounds. The recorded lines and rows
play no part, so a chain traces the same inputs whatever slopes its lines take.

## Inputs
* none

## Output
* whether the chain traces `x` to `y`
-/

-- Authors:       Claude Opus 5.6
-- Written:       21-December-2026
-- Last update:   22-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- The chain with exact ReLUs maps `x` to `y`, every ReLU's input within its bounds. -/
def CrownNet.Traces : {n k : ℕ} → CrownNet 𝕋 n k → Vec ℝ n → Vec ℝ k → Prop
  | _, _, .nil, x, y => y = x
  | _, _, .linear W b rest, x, y =>
    rest.Traces (fun i => ∑ j, toReal (W i j) * x j + toReal (b i)) y
  | _, _, .act p l u _ _ _ _ rest, x, y =>
    (∀ i, toReal (l i) ≤ x i ∧ x i ≤ toReal (u i)) ∧
      rest.Traces (fun i => Real.reluUnless (p i) (x i)) y
  | _, _, .split _ rest, x, y => rest.Traces x y

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Definitions.CrownChain
public import CORALean.NN.Operations.CrownNetStartSlopes

@[expose] public section

/-!
# The slopes of a chain before the first step

CORA.cpp's `priv_crown_bounds`: CROWN's lower slope of a ReLU, one where `u > -l`, and for a product
the share `products` of McCormick's planes, half of each; none keeps the operands' line.

## Inputs
* none

## Output
* the slopes, as `CrownChain.backwardRow` takes them
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def CrownChain.startSlopes : {n k : ℕ} → CrownChain 𝕋 n k → Option 𝕋 → List (Array 𝕋)
  | _, _, .nil, _ => []
  | _, _, .linear _ _ rest, s => rest.startSlopes s
  | _, _, .act p R l u rest, s => (match R with
      | none => ((CrownNet.act p l u l u l u .nil).startSlopes).headD #[]
      | some _ => #[]) :: rest.startSlopes s
  | _, _, .product (q := q) _ _ _ _ _ _ rest, s => (match s with
      | none => [#[], #[]]
      | some g => [Array.replicate q g, Array.replicate q (half one)]) ++ rest.startSlopes s
  | _, _, .softmax _ rest, s => #[] :: #[] :: rest.startSlopes s

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

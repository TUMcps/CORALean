module

public import CORALean.NN.Definitions.CrownNetFloat
public import CORALean.NN.Layers.Definitions.ReluUnless
public import Mathlib.Data.Sign.Defs

@[expose] public section

/-!
# The inputs of a node of ReLU splits

`F.Meets σ x`: with exact ReLUs, the input of every split neuron of the chain `F` lies on its side
of zero: at most zero where the sign is positive (inactive), at least zero where it is negative
(active), as CORA.cpp's crown-bab numbers them. A neuron with the sign zero is not split.

## Inputs
* none

## Output
* whether the input lies in the node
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

/-- With exact ReLUs, every split neuron's input lies on its side of zero at `x`. -/
def CrownNet.Meets : {n k : ℕ} → CrownNet 𝕋 n k → List (Array SignType) → Vec ℝ n → Prop
  | _, _, .nil, _, _ => True
  | _, _, .linear W b rest, σ, x =>
    rest.Meets σ fun i => ∑ j, toReal (W i j) * x j + toReal (b i)
  | _, _, .act p _ _ _ _ _ _ rest, σ, x =>
    (∀ i, ((σ.headD #[]).getD i.val 0 = 1 → x i ≤ 0) ∧
        ((σ.headD #[]).getD i.val 0 = -1 → 0 ≤ x i)) ∧
      rest.Meets σ.tail fun i => Real.reluUnless (p i) (x i)
  | _, _, .split _ rest, σ, x => rest.Meets σ x

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

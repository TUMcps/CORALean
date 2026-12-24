module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.Tensor
public import CORALean.NN.Layers.Definitions.Relu
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Chains of layers with an activation per layer

A chain `x ↦ σ(W x + b)` whose activation is chosen layer by layer: none, `relu`, `sigmoid` or
`tanh`, the last two with the reduction depth `k` of their exponential. The weights are floats;
`ActNet.eval` is the network they describe over ℝ, its
activations exact. Each layer's inputs are the outputs before, so the dimensions chain.
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- The activation of a layer. -/
inductive ActKind where
  | identity
  | relu
  | sigmoid (k : ℕ)
  | tanh (k : ℕ)

/-- The layers, the first in front. -/
inductive ActNet (𝕋 : Type) : ℕ → ℕ → Type where
  | nil {n : ℕ} : ActNet 𝕋 n n
  | layer {n m k : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) (act : ActKind) (rest : ActNet 𝕋 m k) :
      ActNet 𝕋 n k

/-- The activation over ℝ. -/
noncomputable def ActKind.apply : ActKind → ℝ → ℝ
  | .identity, x => x
  | .relu, x => Real.relu x
  | .sigmoid _, x => Real.sigmoid x
  | .tanh _, x => Real.tanh x

/-- The network over ℝ, the stored weights read as reals. -/
noncomputable def ActNet.eval {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] :
    {n k : ℕ} → ActNet 𝕋 n k → Vec ℝ n → Vec ℝ k
  | _, _, .nil, x => x
  | _, _, .layer W b act rest, x =>
    rest.eval fun i => act.apply (∑ j, toReal (W i j) * x j + toReal (b i))

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

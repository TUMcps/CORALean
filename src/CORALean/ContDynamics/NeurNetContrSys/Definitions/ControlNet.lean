module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.Global.Float.ToRealMatMulVec
public import CORALean.NN.Layers.Definitions.LeakyRelu
public import CORALean.NN.Layers.Definitions.Relu
public import CORALean.NN.Layers.Definitions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# The controller of a closed loop as data

The network of `neurNetContrSys` as a list of layers with their weights, so that both of its
readings are functions of it: the exact controller `ControlNet.eval` over ℝ, and the zonotope
enclosure of its layers (`ControlNet.enclose`). The layers are the linear one (a convolution is
the linear layer of its stencil matrix), relu, leaky relu, sigmoid and tanh; each keeps the
generators of its argument in front, which the joint set of the loop needs.
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open CORALean.Float FloatOps SoundFloatArithmetic Matrix


-- ========================================  MAIN TYPE  ========================================= --

/-- The line of sigmoid and tanh: CORA's `poly_method` with its `regression_error`. -/
inductive SCurveRule where
  | singh | curvature | regression | regressionExtremum
  deriving DecidableEq

/-- A layer of the controller from `n` to `m` neurons; `k` is the depth of the reduction of the
elementary function. The slope of leaky relu is at most one, the condition of its line. -/
inductive ControlLayer (𝕋 : Type) [FloatOps 𝕋] : ℕ → ℕ → Type where
  | linear {n m : ℕ} (W : Mat 𝕋 m n) (b : Vec 𝕋 m) : ControlLayer 𝕋 n m
  | relu {n : ℕ} : ControlLayer 𝕋 n n
  | leakyRelu {n : ℕ} (α : 𝕋) (hα : le α one = true) : ControlLayer 𝕋 n n
  | sigmoid {n : ℕ} (rule : SCurveRule) (k : ℕ) : ControlLayer 𝕋 n n
  | tanh {n : ℕ} (rule : SCurveRule) (k : ℕ) : ControlLayer 𝕋 n n

/-- The layers of the controller, the first in front, the dimensions chaining. -/
inductive ControlNet (𝕋 : Type) [FloatOps 𝕋] : ℕ → ℕ → Type where
  | nil {n : ℕ} : ControlNet 𝕋 n n
  | cons {n k m : ℕ} (L : ControlLayer 𝕋 n k) (rest : ControlNet 𝕋 k m) : ControlNet 𝕋 n m

variable {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋]

/-- The function of a layer over ℝ, the stored weights read as reals. -/
noncomputable def ControlLayer.eval : {n m : ℕ} → ControlLayer 𝕋 n m → Vec ℝ n → Vec ℝ m
  | _, _, .linear W b => fun x => toRealMat W *ᵥ x + toRealVec b
  | _, _, .relu => fun x i => Real.relu (x i)
  | _, _, .leakyRelu α _ => fun x i => Real.leakyRelu (toReal α) (x i)
  | _, _, .sigmoid _ _ => fun x i => Real.sigmoid (x i)
  | _, _, .tanh _ _ => fun x i => Real.tanh (x i)

/-- The controller over ℝ: its layers in turn. -/
noncomputable def ControlNet.eval : {n m : ℕ} → ControlNet 𝕋 n m → Vec ℝ n → Vec ℝ m
  | _, _, .nil => id
  | _, _, .cons L rest => rest.eval ∘ L.eval

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

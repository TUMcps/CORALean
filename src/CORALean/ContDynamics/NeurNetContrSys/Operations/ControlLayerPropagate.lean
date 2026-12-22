module

public import CORALean.ContDynamics.NeurNetContrSys.Definitions.ControlNet
public import CORALean.NN.Layers.Operations.LeakyRelu
public import CORALean.NN.Layers.Operations.Linear
public import CORALean.NN.Layers.Operations.Relu
public import CORALean.NN.Layers.Operations.Sigmoid
public import CORALean.NN.Layers.Operations.SigmoidRegression
public import CORALean.NN.Layers.Operations.SigmoidRegressionExact
public import CORALean.NN.Layers.Operations.SigmoidSingh
public import CORALean.NN.Layers.Operations.Tanh
public import CORALean.NN.Layers.Operations.TanhRegression
public import CORALean.NN.Layers.Operations.TanhRegressionExact
public import CORALean.NN.Layers.Operations.TanhSingh

@[expose] public section

/-!
# A layer of a controller as a set propagation

The layer of `NN/Layers` a `ControlLayer` stands for, at any set representation: the linear map, or
the line of the activation at its rule.

## Inputs
* `L` – layer of the controller

## Output
* the set propagation of the layer
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet

variable {n m : ℕ} {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.IntervalOuter S 𝕋] [Float.OfInterval S 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

def ControlLayer.propagate (L : ControlLayer 𝕋 n m) : Layer S n m :=
  match L with
  | .linear W b => Layer.linear W b
  | .relu => Layer.relu
  | .leakyRelu α _ => Layer.leakyRelu α
  | .sigmoid .singh k => Layer.sigmoidSingh k
  | .sigmoid .curvature k => Layer.sigmoid k
  | .sigmoid .regression k => Layer.sigmoidRegression k
  | .sigmoid .regressionExtremum k => Layer.sigmoidRegressionExact k
  | .tanh .singh k => Layer.tanhSingh k
  | .tanh .curvature k => Layer.tanh k
  | .tanh .regression k => Layer.tanhRegression k
  | .tanh .regressionExtremum k => Layer.tanhRegressionExact k

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

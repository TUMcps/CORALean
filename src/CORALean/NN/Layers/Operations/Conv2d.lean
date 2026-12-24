module

public import CORALean.NN.Layers.Operations.Basic
public import CORALean.NN.Layers.Operations.Conv2dGeometryMat
public import CORALean.NN.Layers.Operations.Linear

@[expose] public section

/-!
# The two-dimensional convolution layer

CORA's `nnConv2DLayer` at CORA.cpp's geometry: `Layer.linear` at the stencil matrix of the
convolution (`Conv2dGeometry.mat`). Every entry of the matrix is a stored weight or zero, so nothing
rounds before `Layer.linear`. A transposed convolution of stride and dilation one runs as this layer
at `Conv2dGeometry.flip`.

## Inputs
* `g` – geometry of the convolution
* `K` – kernel, a row of `g.taps` entries per output channel
* `b` – bias of every output neuron

## Output
* layer convolving with the kernel
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋] {n : ℕ}


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Layer.linear` at the stencil of the geometry `g`. -/
def Layer.conv2d (g : Conv2dGeometry) (K : Fin g.outC → Fin g.taps → 𝕋) (b : Vec 𝕋 g.outDim) :
    Layer S n g.outDim :=
  Layer.linear (g.mat K) b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

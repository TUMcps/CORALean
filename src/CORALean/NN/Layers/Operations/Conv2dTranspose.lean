module

public import CORALean.NN.Layers.Operations.Conv2dGeometryMat
public import CORALean.NN.Layers.Operations.Linear

@[expose] public section

/-!
# The two-dimensional transposed convolution layer

CORA's `nnConvTranspose2DLayer` at CORA.cpp's geometry: `g` is the convolution from the layer's
output image back to its input image, and the layer is `Layer.linear` at the transpose of its
stencil matrix (`Conv2dGeometry.mat`), for any stride, dilation, pads and groups. An output padding
is part of `g`'s input size: rows and columns that no window of `g` reaches get the bias alone.
Every entry of the matrix is a stored weight or zero, so nothing rounds before `Layer.linear`.

## Inputs
* `g` – geometry of the convolution from the output back to the input
* `K` – kernel, a row of `g.taps` entries per input channel of the layer
* `b` – bias of every output neuron

## Output
* layer applying the transposed convolution
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋]


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Layer.linear` at the transposed stencil of the geometry `g`. -/
def Layer.conv2dTranspose (g : Conv2dGeometry) (K : Fin g.outC → Fin g.taps → 𝕋)
    (b : Vec 𝕋 g.inDim) : Layer S g.outDim g.inDim :=
  let W : Mat 𝕋 g.outDim g.inDim := g.mat K
  Layer.linear (fun j i => W i j) b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

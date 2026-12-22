module

public import CORALean.NN.Layers.Operations.Basic
public import CORALean.NN.Layers.Operations.Linear
public import CORALean.Global.StepOf

@[expose] public section

/-!
# The two-dimensional convolution layer

CORA's `nnConv2DLayer` at CORA.cpp's geometry: `Layer.linear` at the stencil matrix of the
convolution. Output `j` is entry `(o, y, x)` of the output image, tap `l` entry `(ci, ky, kx)` of
its channel's kernel, both row-major; a tap on the padding reads nothing. Every entry of the matrix
is a stored weight or zero, so nothing rounds before `Layer.linear`. A transposed convolution of
stride and dilation one runs as this layer at `Conv2dGeometry.flip`.

## Inputs
* `g` – geometry of the convolution
* `K` – kernel, a row of `g.taps` entries per output channel
* `b` – bias of every output neuron

## Output
* layer convolving with the kernel
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open ContSet ContSetLike Float Float.FloatOps

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋] {n : ℕ}


-- ------------------------------------------  STEPS  ------------------------------------------- --

/-- The input tap `l` of output `j` reads, as a row-major index; none on the padding. -/
@[step_of Layer.conv2d]
def Layer.step_conv2dTap (g : Conv2dGeometry) (j l : ℕ) : Option ℕ :=
  let (o, y, x) := (j / (g.Ho * g.Wo), j / g.Wo % g.Ho, j % g.Wo)
  let (ci, ky, kx) := (l / (g.kh * g.kw), l / g.kw % g.kh, l % g.kw)
  let (py, px) := (y * g.sh + ky * g.dh, x * g.sw + kx * g.dw)
  if g.pt ≤ py ∧ py < g.pt + g.H ∧ g.pl ≤ px ∧ px < g.pl + g.Wd then
    some (((o / (g.outC / g.groups) * g.cg + ci) * g.H + (py - g.pt)) * g.Wd + (px - g.pl))
  else none

/-- The stencil matrix: the weight of the first tap reading the input, else zero. -/
@[step_of Layer.conv2d]
def Layer.step_conv2dMat (g : Conv2dGeometry) (K : Fin g.outC → Fin g.taps → 𝕋) :
    Mat 𝕋 g.outDim n :=
  fun j i => Fin.foldr g.taps (fun l acc => if Layer.step_conv2dTap g j.1 l.1 = some i.1 then
    (if h : j.1 / (g.Ho * g.Wo) < g.outC then K ⟨_, h⟩ l else zero) else acc) zero


-- =====================================  MAIN DEFINITION  ====================================== --

/-- `Layer.linear` at the stencil of the geometry `g`. -/
def Layer.conv2d (g : Conv2dGeometry) (K : Fin g.outC → Fin g.taps → 𝕋) (b : Vec 𝕋 g.outDim) :
    Layer S n g.outDim :=
  Layer.linear (Layer.step_conv2dMat g K) b

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

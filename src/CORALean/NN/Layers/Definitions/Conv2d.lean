module

public import CORALean.NN.Layers.Definitions.Basic
public import CORALean.NN.Layers.Operations.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# The two-dimensional convolution and its transpose over ℝ

An image is a function of the channel, row and column; a kernel one of the output channel, the
input channel within its group, and the kernel row and column. `conv` is the convolution of the
zero-padded input, `convTranspose` its adjoint, which scatters every output entry back onto the
inputs it was gathered from. `unflip` reads the kernel of `Conv2dGeometry.flip`, the convolution
CORA.cpp runs a transposed convolution of stride one as.

## Inputs
* `K` – kernel
* `x` – image
* `o` – output channel
* `y` – output row
* `x'` – output column

## Output
* the convolved, or transposed-convolved, image
-/

-- Authors:       Claude Sonnet 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

namespace Conv2dGeometry

variable (g : Conv2dGeometry)


-- =====================================  MAIN DEFINITION  ====================================== --

/-- Entry `(o, y, x')` of the convolution of the image `x` by the kernel `K`. -/
noncomputable def conv (K : ℕ → ℕ → ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℕ → ℝ) (o y x' : ℕ) : ℝ :=
  ∑ ci ∈ Finset.range g.cg, ∑ ky ∈ Finset.range g.kh, ∑ kx ∈ Finset.range g.kw,
    K o ci ky kx * g.padded x (o / (g.outC / g.groups) * g.cg + ci) (y * g.sh + ky * g.dh)
      (x' * g.sw + kx * g.dw)

/-- Entry `(c, h, w)` of the transposed convolution of the image `y` by the kernel `K`: the adjoint
of `conv`, every output entry added to each input it reads, at that input's weight. -/
noncomputable def convTranspose (K : ℕ → ℕ → ℕ → ℕ → ℝ) (y : ℕ → ℕ → ℕ → ℝ) (c h w : ℕ) : ℝ :=
  ∑ o ∈ Finset.range g.outC, ∑ ky ∈ Finset.range g.kh, ∑ kx ∈ Finset.range g.kw,
    ∑ i ∈ Finset.range g.Ho, ∑ j ∈ Finset.range g.Wo, ∑ ci ∈ Finset.range g.cg,
      if o / (g.outC / g.groups) * g.cg + ci = c ∧ i * g.sh + ky * g.dh = h + g.pt ∧
          j * g.sw + kx * g.dw = w + g.pl
        then K o ci ky kx * y o i j else 0

/-- The kernel of `g.flip` read back as `g`'s: the channels swapped, the kernel turned by 180
degrees. -/
noncomputable def unflip (K : ℕ → ℕ → ℕ → ℕ → ℝ) (o c ky kx : ℕ) : ℝ :=
  K c o (g.kh - 1 - ky) (g.kw - 1 - kx)

end Conv2dGeometry

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

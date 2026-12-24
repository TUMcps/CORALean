module

public import CORALean.NN.Layers.Operations.Conv2d
public import CORALean.NN.Layers.Theorems.Conv2dGeometryMatMulVec
public import CORALean.NN.Layers.Theorems.LinearEncloses

@[expose] public section

/-!
# What `Layer.conv2d` encloses

The convolution the stored kernel denotes over ℝ (`Conv2dGeometry.conv`): the zero-padded input,
read at the strided and dilated positions of its group's channels, weighted and summed, plus the
bias. It is the linear layer's soundness at the stencil matrix (`Conv2dGeometry.mat_mulVec`).

## Inputs
* `g` – geometry of the convolution
* `K` – kernel, a row per output channel
* `b` – bias of every output neuron

## Hypotheses
* `hg` – the geometry is valid

## Conclusion
* the layer encloses the convolution
-/

-- Authors:       Claude Sonnet 5.6, Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   24-December-2026
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean

open Matrix ContSet ContSetLike Float Float.FloatOps Float.SoundFloatArithmetic

variable {𝕋 : Type} [Float.FloatOps 𝕋] [Float.SoundFloatArithmetic 𝕋]
  {S : ℕ → Type} [∀ n, ContSetLike (S n) (Vec ℝ n)] [∀ n, Plus (S n) (Vec ℝ n)]
  [Mtimes (Mat 𝕋) S] [Float.OfInterval S 𝕋] {n : ℕ}


-- =======================================  MAIN THEOREM  ======================================= --

/-- The layer encloses the convolution of the stored kernel: `x` is read as the `C x H x Wd` image
row-major (`n` is `g.inDim` where CORA.cpp calls it), output `j` is entry
`(j / (Ho Wo), j / Wo % Ho, j % Wo)`. -/
theorem Layer.conv2d_encloses (g : Conv2dGeometry) (hg : g.IsValid)
    (K : Fin g.outC → Fin g.taps → 𝕋) (b : Vec 𝕋 g.outDim) : -- --- CONCL ---
    (Layer.conv2d (S := S) g K b).Encloses fun (x : Vec ℝ n) j =>
      g.conv (fun o ci ky kx => if h : o < g.outC ∧ (ci * g.kh + ky) * g.kw + kx < g.taps
          then toReal (K ⟨o, h.1⟩ ⟨_, h.2⟩) else 0)
        (fun c h w => if hi : (c * g.H + h) * g.Wd + w < n then x ⟨_, hi⟩ else 0)
        (j.1 / (g.Ho * g.Wo)) (j.1 / g.Wo % g.Ho) (j.1 % g.Wo) + toReal (b j) := by -- --- PROOF ---
  refine (Layer.linear_encloses _ b).congr fun x => funext fun j => ?_
  symm
  show (toRealMat (g.mat K) *ᵥ x) j + toReal (b j) = _
  rw [Conv2dGeometry.mat_mulVec g hg K x j]

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

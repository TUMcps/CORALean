module

public import CORALean.Global.Float.SoundFloatArithmetic
public import CORALean.NN.Layers.Definitions.Relu

@[expose] public section

/-!
# `FactorNeuron`: a crossing ReLU neuron over the factors of a zonotope

What CORA.cpp's table of the splittable neurons (`priv_split_table`) keeps of a neuron whose input
crosses zero: its input `v = c + G β + e` and its output `ReLU(v) = c' + G' β + e'` over the factors
`β` of one zonotope, `|e|` and `|e'|` at most a radius, and bounds of `v`.

## Inputs
* `𝕋` – the dtype

## Output
* the type of such a neuron, and whether an input `v` agrees with it
-/

-- Authors:       Claude Opus 5.6
-- Written:       22-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean.Float

open FloatOps SoundFloatArithmetic


-- ========================================  MAIN TYPE  ========================================= --

/-- The input's coefficients (zero beyond their size), center and radius, the output's, and the
bounds of the input. -/
structure FactorNeuron (𝕋 : Type) where
  rowIn : Array 𝕋
  cIn : 𝕋
  rIn : 𝕋
  rowOut : Array 𝕋
  cOut : 𝕋
  rOut : 𝕋
  l : 𝕋
  u : 𝕋

/-- Whether the neuron's input is `v` at the weights `β` of the first `N` factors: `v` in its
bounds, the lower one at most zero, and `v` and `ReLU(v)` within the radii of their affine forms. -/
def FactorNeuron.Holds {𝕋 : Type} [FloatOps 𝕋] [SoundFloatArithmetic 𝕋] (ν : FactorNeuron 𝕋)
    (N : ℕ) (β : ℕ → ℝ) (v : ℝ) : Prop :=
  (toReal ν.l ≤ v ∧ v ≤ toReal ν.u ∧ toReal ν.l ≤ 0) ∧
    |v - (toReal ν.cIn + ∑ g ∈ Finset.range N, toReal (ν.rowIn.getD g zero) * β g)| ≤
      toReal ν.rIn ∧
    |Real.relu v - (toReal ν.cOut + ∑ g ∈ Finset.range N, toReal (ν.rowOut.getD g zero) * β g)| ≤
      toReal ν.rOut

end CORALean.Float


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

module

public import CORALean.NN.Layers.Definitions.Relu
public import CORALean.NN.Layers.Definitions.Sigmoid
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Real.Sign

@[expose] public section

/-!
# The activations of one neuron, by name

The activations of CORA.cpp's layers that act on one neuron, and their functions: `reciprocal` is
`1 / max(t, 1)`, a softmax's part, and `cube` is `(t · t) · t`.

## Inputs
* none

## Output
* the function of a name
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- ========================================  MAIN TYPE  ========================================= --

/-- The activations of CORA.cpp's layers that act on one neuron, by name. -/
inductive ActivationName where
  | identity | relu | sigmoid | tanh | exp | sin | cos | reciprocal | square | cube | sign | floor

/-- The function of the name. -/
noncomputable def ActivationName.fn : ActivationName → ℝ → ℝ
  | .identity, t => t
  | .relu, t => Real.relu t
  | .sigmoid, t => Real.sigmoid t
  | .tanh, t => Real.tanh t
  | .exp, t => Real.exp t
  | .sin, t => Real.sin t
  | .cos, t => Real.cos t
  | .reciprocal, t => 1 / max t 1
  | .square, t => t * t
  | .cube, t => t * t * t
  | .sign, t => Real.sign t
  | .floor, t => ⌊t⌋

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

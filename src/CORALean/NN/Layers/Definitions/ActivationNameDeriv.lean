module

public import CORALean.NN.Layers.Definitions.ActivationName

@[expose] public section

/-!
# The derivatives of the activations, by name

CORA.cpp's `priv_derivative`: the derivative of the function of a name, and `0` at its kinks and
steps (`ActivationName.fn_hasDerivAt` says where it is the derivative).

## Inputs
* none

## Output
* the derivative at `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

noncomputable def ActivationName.deriv : ActivationName → ℝ → ℝ
  | .identity, _ => 1
  | .relu, t => if 0 < t then 1 else 0
  | .sigmoid, t => Real.sigmoid t * (1 - Real.sigmoid t)
  | .tanh, t => 1 - Real.tanh t * Real.tanh t
  | .exp, t => Real.exp t
  | .sin, t => Real.cos t
  | .cos, t => -Real.sin t
  | .reciprocal, t => if 1 < t then -(1 / max t 1 * (1 / max t 1)) else 0
  | .square, t => t + t
  | .cube, t => t * t * 3
  | .sign, _ => 0
  | .floor, _ => 0

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --

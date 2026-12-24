module

public import CORALean.NN.Layers.Definitions.ActivationName

@[expose] public section

/-!
# Where an activation has a derivative

Everywhere but at the kinks of `relu` and `reciprocal`, the jump of `sign` and the steps of
`floor`.

## Inputs
* none

## Output
* whether the function of the name is differentiable at `t`
-/

-- Authors:       Claude Opus 5.6
-- Written:       24-December-2026
-- Last update:   ---
-- Reviewed:      ---


-- ----------------------------------------  BEGIN CODE  ---------------------------------------- --

namespace CORALean


-- =====================================  MAIN DEFINITION  ====================================== --

def ActivationName.IsSmoothAt : ActivationName → ℝ → Prop
  | .relu, t => t ≠ 0
  | .sign, t => t ≠ 0
  | .reciprocal, t => t ≠ 1
  | .floor, t => ∀ m : ℤ, t ≠ m
  | _, _ => True

end CORALean


-- ---------------------------------------  END OF CODE  ---------------------------------------- --
